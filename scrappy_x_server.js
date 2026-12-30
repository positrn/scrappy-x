/**
 * ============================================================================
 * SCRAPPY X — Zero-Dependency Authoritative Multiplayer Server (Path B)
 * ============================================================================
 * Supports:
 *   - 4 to 8 real players per room (2v2 / 3v3 / 4v4 open lobbies, zero bots)
 *   - Built-in RFC 6455 WebSocket server (NO npm install required!)
 *   - Built-in HTTP server:
 *       * GET /health          -> JSON status for Render / Fly.io / Railway
 *       * GET /                -> Serves ./scrappy_x.html if in same folder
 *   - Authoritative 60Hz fixed-timestep 3D physics + 25Hz compact snapshots
 *   - Unified C1-smooth goal-side funnel ramp SDF matching Scrappy X v10+
 *   - Host config sync so v1–v12 physics tweaks match 1:1 automatically
 *   - Privacy-first protocol: Heat is sent ONLY inside each player's private
 *     "you" field and never broadcast to opponents or teammates
 *   - Exact match rules: 4:00 regulation + Double-Ball Chaos Overtime
 *     (60s round with 2 smaller balls, +30s repeats if still tied)
 *   - Elastic player-vs-player knockback collisions (zero health bars)
 *
 * Local Mac + iPad LAN Quick Start:
 *   1. Put scrappy_x_server.js (and optionally patched scrappy_x.html) in a folder
 *   2. Run:  node scrappy_x_server.js
 *   3. Open the printed http://<your-mac-ip>:8080 URL on your Mac & iPad!
 *
 * Cloud Deploy (Render / Fly.io / Railway):
 *   - Start command: node scrappy_x_server.js
 *   - Health check path: /health
 *   - Respects process.env.PORT automatically (default 8080)
 * ============================================================================
 */
'use strict';

const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const os = require('os');

// ----------------------------------------------------------------------------
// 1. SERVER CONSTANTS & DEFAULT ARENA / PHYSICS CONFIG
// ----------------------------------------------------------------------------
const PORT = Math.max(1, parseInt(process.env.PORT || '8080', 10) || 8080);
const HOST = process.env.HOST || '0.0.0.0';
const MAX_PLAYERS_PER_ROOM = 8;
const MAX_ROOMS = 64;
const TICK_RATE = 60;                 // Fixed physics simulation Hz
const TICK_DT = 1 / TICK_RATE;
const SNAPSHOT_INTERVAL = 0.04;       // 25Hz snapshot broadcast (~40ms)
const MAX_WS_PAYLOAD = 65536;         // 64 KB frame guard
const PING_INTERVAL_MS = 15000;
const STALE_CLIENT_MS = 38000;
const ROOM_IDLE_TTL_MS = 120000;
const ROOM_CODE_CHARS = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';

// Exact v11 goal sizes & v2+ spacious pit dimensions
const ARENA_PRESETS = {
  '2v2': { label: '2V2 PIT', halfW: 84,  halfL: 125, height: 56, cornerR: 12.0, goalW: 42.5, goalH: 22.0, goalD: 12.0 },
  '3v3': { label: '3V3 PIT', halfW: 102, halfL: 150, height: 64, cornerR: 13.5, goalW: 46.0, goalH: 23.5, goalD: 13.5 },
  '4v4': { label: '4V4 PIT', halfW: 120, halfL: 176, height: 72, cornerR: 15.0, goalW: 50.0, goalH: 25.0, goalD: 15.0 }
};

// Safe defaults mirroring patched Scrappy X physics (overridden cleanly by host hello)
const DEFAULT_CFG = {
  arenaHalfW: 84,
  arenaHalfL: 125,
  arenaHeight: 56,
  cornerRadius: 12.0,
  goalWidth: 42.5,
  goalHeight: 22.0,
  goalDepth: 12.0,
  ballRadius: 6.4,
  ballRestitution: 0.72,
  mechRadius: 2.7,
  gravity: 62.0,
  fallGravityMult: 1.42,
  ballGravity: 37.0,
  mechAirDrag: 0.16,
  ballAirDrag: 0.08,
  ballGroundFriction: 0.62,
  substeps: 3,
  runSpeed: 28.0,
  sprintSpeed: 44.6,
  groundAccel: 130.0,
  airAccel: 41.0,
  jumpVelocity: 31.1,
  jumpCutMult: 0.56,
  doubleJumpVel: 31.1,
  wallJumpUp: 29.3,
  wallJumpPush: 26.0,
  maxAirKicks: 3,
  softLimit: 100.0,
  hardLimit: 110.0,
  sprintHeatRate: 9.9,
  jumpHeatCost: 3.0,
  doubleJumpHeatCost: 5.5,
  wallJumpHeatCost: 4.0,
  kickHeatCost: 11.0,
  punchHeatCost: 7.5,
  lungeHeatCost: 30.0,
  pulseHeatCost: 8.5,
  passiveCoolRate: 14.5,
  quickCoolRate: 44.0,
  kickReach: 10.6,
  kickBallImpulse: 44.0,
  kickUpBoost: 13.0,
  kickSelfUpGround: 15.75,
  kickSelfUpAir: 18.3,
  kickSelfFwd: 12.0,
  punchReach: 10.2,
  punchBallImpulse: 42.0,
  punchUpBoost: 11.5,
  lungeSpeed: 54.0,
  lungeDuration: 0.34,
  lungeBallImpulse: 66.0,
  lungeUpBoost: 14.0,
  lungeMaxHeatAllowed: 94.0,
  pulseSpeed: 124.0,
  pulseNudge: 4.4,
  pulseUpBoost: 0.5
};

const MATCH_REGULATION_SEC = 240.0;   // 4:00 regulation
const OT_FIRST_ROUND_SEC = 60.0;      // 60s Double-Ball Chaos OT
const OT_REPEAT_ROUND_SEC = 30.0;     // +30s repeats if still tied
const OT_BALL_SCALE = 0.72;           // Smaller chaos footballs in OT
const GOAL_CELEBRATION_SEC = 2.3;
const COUNTDOWN_SEC = 2.4;

// Numeric sanitization ranges so hostile/malformed client cfg can never poison physics
const CFG_LIMITS = {
  arenaHalfW: [30, 220],
  arenaHalfL: [40, 320],
  arenaHeight: [22, 120],
  cornerRadius: [4, 28],
  goalWidth: [14, 90],
  goalHeight: [8, 45],
  goalDepth: [5, 30],
  ballRadius: [1.5, 16],
  ballRestitution: [0.35, 0.96],
  mechRadius: [1.0, 6.0],
  gravity: [15, 140],
  fallGravityMult: [1.0, 2.5],
  ballGravity: [10, 100],
  mechAirDrag: [0, 2.0],
  ballAirDrag: [0, 1.0],
  ballGroundFriction: [0, 4.0],
  substeps: [2, 6],
  runSpeed: [10, 75],
  sprintSpeed: [14, 110],
  groundAccel: [20, 320],
  airAccel: [8, 160],
  jumpVelocity: [10, 75],
  jumpCutMult: [0.25, 0.98],
  doubleJumpVel: [10, 75],
  wallJumpUp: [10, 75],
  wallJumpPush: [8, 70],
  maxAirKicks: [1, 6],
  softLimit: [60, 150],
  hardLimit: [70, 180],
  sprintHeatRate: [1, 60],
  jumpHeatCost: [0, 30],
  doubleJumpHeatCost: [0, 30],
  wallJumpHeatCost: [0, 30],
  kickHeatCost: [0, 40],
  punchHeatCost: [0, 40],
  lungeHeatCost: [0, 60],
  pulseHeatCost: [0, 40],
  passiveCoolRate: [2, 60],
  quickCoolRate: [10, 120],
  kickReach: [4, 24],
  kickBallImpulse: [10, 120],
  kickUpBoost: [0, 40],
  kickSelfUpGround: [0, 45],
  kickSelfUpAir: [0, 45],
  kickSelfFwd: [0, 45],
  punchReach: [4, 24],
  punchBallImpulse: [10, 120],
  punchUpBoost: [0, 35],
  lungeSpeed: [20, 120],
  lungeDuration: [0.1, 0.8],
  lungeBallImpulse: [15, 160],
  lungeUpBoost: [0, 45],
  lungeMaxHeatAllowed: [50, 120],
  pulseSpeed: [40, 240],
  pulseNudge: [0, 20],
  pulseUpBoost: [0, 12]
};

function sanitizeCfg(raw) {
  const out = Object.assign({}, DEFAULT_CFG);
  if (!raw || typeof raw !== 'object') return out;
  for (const key of Object.keys(CFG_LIMITS)) {
    const val = Number(raw[key]);
    if (Number.isFinite(val)) {
      const [lo, hi] = CFG_LIMITS[key];
      out[key] = Math.max(lo, Math.min(hi, val));
    }
  }
  out.substeps = Math.round(out.substeps);
  out.maxAirKicks = Math.round(out.maxAirKicks);
  if (out.hardLimit <= out.softLimit) out.hardLimit = out.softLimit + 10;
  return out;
}

function sanitizeName(str, fallback) {
  if (typeof str !== 'string') return fallback;
  const clean = str.replace(/[^A-Za-z0-9 _\-]/g, '').trim().slice(0, 14);
  return clean.length > 0 ? clean.toUpperCase() : fallback;
}

function normalizeCode(str) {
  if (typeof str !== 'string') return '';
  return str.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);
}

function round2(n) {
  return Math.round(n * 100) / 100;
}

function round3(n) {
  return Math.round(n * 1000) / 1000;
}

function clamp(v, lo, hi) {
  return v < lo ? lo : (v > hi ? hi : v);
}

function angleDiff(a, b) {
  let d = a - b;
  while (d > Math.PI) d -= Math.PI * 2;
  while (d < -Math.PI) d += Math.PI * 2;
  return d;
}

// ----------------------------------------------------------------------------
// 2. MINIMAL ZERO-DEPENDENCY RFC 6455 WEBSOCKET CONNECTION WRAPPER
// ----------------------------------------------------------------------------
class WsClient {
  constructor(socket, id) {
    this.socket = socket;
    this.id = id;
    this.open = true;
    this.lastSeen = Date.now();
    this.room = null;
    this.buffer = Buffer.alloc(0);
    this.fragOpcode = 0;
    this.fragChunks = [];
    this.fragLen = 0;
    this.handlers = { message: null, close: null };

    try { socket.setNoDelay(true); } catch (_) {}

    socket.on('data', (chunk) => this._onData(chunk));
    socket.on('end', () => this._finishClose());
    socket.on('close', () => this._finishClose());
    socket.on('error', () => this._finishClose());
  }

  onMessage(fn) { this.handlers.message = fn; }
  onClose(fn) { this.handlers.close = fn; }

  sendJson(obj) {
    if (!this.open) return;
    try {
      const payload = Buffer.from(JSON.stringify(obj), 'utf8');
      this._sendFrame(0x1, payload);
    } catch (_) {
      this._finishClose();
    }
  }

  ping() {
    if (!this.open) return;
    try {
      this._sendFrame(0x9, Buffer.alloc(0));
    } catch (_) {
      this._finishClose();
    }
  }

  close(code = 1000, reason = '') {
    if (!this.open) return;
    try {
      const rBuf = Buffer.from(reason.slice(0, 120), 'utf8');
      const payload = Buffer.alloc(2 + rBuf.length);
      payload.writeUInt16BE(code, 0);
      rBuf.copy(payload, 2);
      this._sendFrame(0x8, payload);
    } catch (_) {}
    this._finishClose();
    try { this.socket.end(); } catch (_) {}
  }

  _sendFrame(opcode, payload) {
    const len = payload.length;
    let header;
    if (len < 126) {
      header = Buffer.alloc(2);
      header[0] = 0x80 | (opcode & 0x0f);
      header[1] = len;
    } else if (len < 65536) {
      header = Buffer.alloc(4);
      header[0] = 0x80 | (opcode & 0x0f);
      header[1] = 126;
      header.writeUInt16BE(len, 2);
    } else {
      header = Buffer.alloc(10);
      header[0] = 0x80 | (opcode & 0x0f);
      header[1] = 127;
      header.writeUInt32BE(Math.floor(len / 4294967296), 2);
      header.writeUInt32BE(len >>> 0, 6);
    }
    this.socket.write(Buffer.concat([header, payload]));
  }

  _onData(chunk) {
    this.lastSeen = Date.now();
    this.buffer = this.buffer.length === 0 ? chunk : Buffer.concat([this.buffer, chunk]);
    if (this.buffer.length > MAX_WS_PAYLOAD * 2) {
      this.close(1009, 'Buffer overflow');
      return;
    }

    while (this.buffer.length >= 2) {
      const b0 = this.buffer[0];
      const b1 = this.buffer[1];
      const fin = (b0 & 0x80) !== 0;
      const opcode = b0 & 0x0f;
      const masked = (b1 & 0x80) !== 0;
      let payloadLen = b1 & 0x7f;
      let offset = 2;

      if (payloadLen === 126) {
        if (this.buffer.length < 4) return;
        payloadLen = this.buffer.readUInt16BE(2);
        offset = 4;
      } else if (payloadLen === 127) {
        if (this.buffer.length < 10) return;
        const hi = this.buffer.readUInt32BE(2);
        const lo = this.buffer.readUInt32BE(6);
        if (hi > 0 || lo > MAX_WS_PAYLOAD) {
          this.close(1009, 'Message too large');
          return;
        }
        payloadLen = lo;
        offset = 10;
      }

      if (payloadLen > MAX_WS_PAYLOAD) {
        this.close(1009, 'Message too large');
        return;
      }

      const maskBytes = masked ? 4 : 0;
      const totalLen = offset + maskBytes + payloadLen;
      if (this.buffer.length < totalLen) return;

      let maskKey = null;
      if (masked) {
        maskKey = this.buffer.subarray(offset, offset + 4);
        offset += 4;
      }
      const payload = Buffer.from(this.buffer.subarray(offset, offset + payloadLen));
      this.buffer = this.buffer.subarray(totalLen);

      if (masked && maskKey) {
        for (let i = 0; i < payload.length; i++) {
          payload[i] ^= maskKey[i & 3];
        }
      }

      // Control frames
      if (opcode === 0x8) { // Close
        this.close(1000);
        return;
      }
      if (opcode === 0x9) { // Ping -> Pong
        try { this._sendFrame(0xA, payload); } catch (_) {}
        continue;
      }
      if (opcode === 0xA) { // Pong
        continue;
      }

      // Data frames (supports fragmented messages)
      if (opcode === 0x1 || opcode === 0x2) {
        if (fin) {
          this._dispatchText(payload.toString('utf8'));
        } else {
          this.fragOpcode = opcode;
          this.fragChunks = [payload];
          this.fragLen = payload.length;
        }
      } else if (opcode === 0x0 && this.fragOpcode) {
        this.fragLen += payload.length;
        if (this.fragLen > MAX_WS_PAYLOAD) {
          this.close(1009, 'Fragmented message too large');
          return;
        }
        this.fragChunks.push(payload);
        if (fin) {
          const full = Buffer.concat(this.fragChunks).toString('utf8');
          this.fragOpcode = 0;
          this.fragChunks = [];
          this.fragLen = 0;
          this._dispatchText(full);
        }
      }
    }
  }

  _dispatchText(rawText) {
    if (!this.handlers.message) return;
    let msg;
    try {
      msg = JSON.parse(rawText);
    } catch (_) {
      return;
    }
    if (msg && typeof msg === 'object') {
      this.handlers.message(msg);
    }
  }

  _finishClose() {
    if (!this.open) return;
    this.open = false;
    try { this.socket.destroy(); } catch (_) {}
    if (this.handlers.close) this.handlers.close();
  }
}

// ----------------------------------------------------------------------------
// 3. UNIFIED C1-SMOOTH GOAL-FUNNEL + ROUNDED CAGE 3D SDF COLLISION SOLVER
// ----------------------------------------------------------------------------
function resolveCageCollision(pos, vel, rad, restitution, isBall, cfg) {
  const hw = cfg.arenaHalfW;
  const hl = cfg.arenaHalfL;
  const h = cfg.arenaHeight;
  const hh = h * 0.5;
  const R = cfg.cornerRadius;
  const ix = hw - R;
  const iy = hh - R;
  const iz = hl - R;
  const gHW = Math.min(cfg.goalWidth * 0.5, ix - 0.5);
  const gH = Math.min(cfg.goalHeight, h - R - 0.5);
  const gD = cfg.goalDepth;
  const funnelW = Math.min(Math.max(11.0, R * 1.15), Math.max(0.5, ix - gHW - 0.5));

  let hitFloor = false;
  let hitWall = false;
  let impactSpeed = 0;
  let outNx = 0, outNy = 1, outNz = 0;

  const absZ = Math.abs(pos.z);
  const absX = Math.abs(pos.x);

  // Case 1: Deep inside recessed goal tunnel (|z| > hl)
  if (absZ > hl + 0.05 && absX < gHW + 1.0 && pos.y < gH + 1.0) {
    if (pos.y < rad) {
      pos.y = rad;
      if (vel.y < 0) { impactSpeed = Math.max(impactSpeed, -vel.y); vel.y = -vel.y * restitution; }
      hitFloor = true; outNx = 0; outNy = 1; outNz = 0;
    }
    if (pos.y > gH - rad) {
      pos.y = gH - rad;
      if (vel.y > 0) { impactSpeed = Math.max(impactSpeed, vel.y); vel.y = -vel.y * restitution; }
      hitWall = true; outNx = 0; outNy = -1; outNz = 0;
    }
    if (absX > gHW - rad) {
      const sx = pos.x >= 0 ? 1 : -1;
      pos.x = sx * (gHW - rad);
      if (vel.x * sx > 0) { impactSpeed = Math.max(impactSpeed, Math.abs(vel.x)); vel.x = -vel.x * restitution; }
      hitWall = true; outNx = -sx; outNy = 0; outNz = 0;
    }
    if (absZ > hl + gD - rad) {
      const sz = pos.z >= 0 ? 1 : -1;
      pos.z = sz * (hl + gD - rad);
      if (vel.z * sz > 0) { impactSpeed = Math.max(impactSpeed, Math.abs(vel.z)); vel.z = -vel.z * (isBall ? 0.35 : restitution); }
      hitWall = true; outNx = 0; outNy = 0; outNz = -sz;
    }
    // Lower side-wall coves inside goal tunnel (matches v10 visual smoothly)
    const innerG = Math.max(0.5, gHW - Math.min(3.5, R * 0.35));
    const coveR = gHW - innerG;
    if (pos.y < coveR && absX > innerG) {
      const sx = pos.x >= 0 ? 1 : -1;
      const dx = absX - innerG;
      const dy = pos.y - coveR;
      const d = Math.hypot(dx, dy);
      const maxD = Math.max(0.05, coveR - rad);
      if (d > maxD) {
        const inv = 1 / d;
        const nx = -sx * dx * inv;
        const ny = -dy * inv;
        pos.x = sx * (innerG + dx * maxD * inv);
        pos.y = coveR + dy * maxD * inv;
        const vn = vel.x * nx + vel.y * ny;
        if (vn < 0) {
          impactSpeed = Math.max(impactSpeed, -vn);
          const j = -(1 + restitution) * vn;
          vel.x += nx * j; vel.y += ny * j;
        }
        outNx = nx; outNy = ny; outNz = 0;
        if (ny > 0.85) hitFloor = true; else hitWall = true;
      }
    }
    return { hitFloor, hitWall, impactSpeed, nx: outNx, ny: outNy, nz: outNz };
  }

  // Case 2: Goal approach mouth chute (|z| > iz and strictly inside mouth opening)
  const inMouthX = absX <= gHW - rad * 0.12;
  const inMouthY = pos.y <= gH - rad * 0.12;
  if (absZ > iz && inMouthX && inMouthY) {
    if (pos.y < rad) {
      pos.y = rad;
      if (vel.y < 0) { impactSpeed = Math.max(impactSpeed, -vel.y); vel.y = -vel.y * restitution; }
      hitFloor = true; outNx = 0; outNy = 1; outNz = 0;
    }
    if (absX > gHW - rad) {
      const sx = pos.x >= 0 ? 1 : -1;
      pos.x = sx * (gHW - rad);
      if (vel.x * sx > 0) { impactSpeed = Math.max(impactSpeed, Math.abs(vel.x)); vel.x = -vel.x * restitution; }
      hitWall = true; outNx = -sx; outNy = 0; outNz = 0;
    }
    return { hitFloor, hitWall, impactSpeed, nx: outNx, ny: outNy, nz: outNz };
  }

  // Case 3: Unified C1-smooth cubic goal-flank funnel ramp SDF + rounded dome shell
  function evalRe(ax) {
    if (ax <= gHW) return 0;
    if (ax >= gHW + funnelW) return R;
    const u = (ax - gHW) / funnelW;
    const oneMinus = 1 - u;
    return R * (1 - oneMinus * oneMinus * oneMinus);
  }
  function evalReDeriv(ax) {
    if (ax <= gHW || ax >= gHW + funnelW) return 0;
    const u = (ax - gHW) / funnelW;
    const oneMinus = 1 - u;
    return (3 * R / funnelW) * oneMinus * oneMinus;
  }

  // Two-pass projection prevents any corner snag between curved funnel and dome shell
  for (let pass = 0; pass < 2; pass++) {
    const px = pos.x;
    const py = pos.y;
    const pz = pos.z;
    const ax = Math.abs(px);
    const sx = px >= 0 ? 1 : -1;
    const sz = pz >= 0 ? 1 : -1;

    // Effective radius bends sharply inward along cubic curve near goal posts
    const inFunnelZone = (Math.abs(pz) > iz - 0.5 && ax > gHW - 0.25 && ax < gHW + funnelW + 0.5 && py < gH + R);
    if (inFunnelZone) {
      const re = evalRe(ax);
      const localIz = hl - re;
      const cx = clamp(px, -ix, ix);
      const cy = clamp(py - hh, -iy, iy) + hh;
      const cz = clamp(pz, -localIz, localIz);

      const dx = px - cx;
      const dy = py - cy;
      const dz = pz - cz;
      const dist = Math.hypot(dx, dy, dz);
      const maxD = Math.max(0.05, Math.max(rad + 0.05, re) - rad);

      if (re > rad + 0.05 && dist > maxD) {
        const inv = 1 / Math.max(1e-5, dist);
        // Exact surface gradient incorporating dRe/d|x| so balls curve INTO the goal!
        const dre = evalReDeriv(ax);
        let gx = dx * inv;
        const gy = dy * inv;
        let gz = dz * inv;
        if (Math.abs(pz) > localIz && dre > 0) {
          gx -= sx * dre * (Math.abs(dz) * inv);
        }
        const gLen = Math.hypot(gx, gy, gz) || 1;
        const nx = -gx / gLen;
        const ny = -gy / gLen;
        const nz = -gz / gLen;
        const push = dist - maxD;
        pos.x += nx * push;
        pos.y += ny * push;
        pos.z += nz * push;

        const vn = vel.x * nx + vel.y * ny + vel.z * nz;
        if (vn < 0) {
          impactSpeed = Math.max(impactSpeed, -vn);
          const j = -(1 + restitution) * vn;
          vel.x += nx * j;
          vel.y += ny * j;
          vel.z += nz * j;
        }
        outNx = nx; outNy = ny; outNz = nz;
        if (ny > 0.90) hitFloor = true; else hitWall = true;
        continue;
      }
      // Side-wall horizontal funnel near goal posts (guide balls inward even at mid-height)
      if (ax > gHW && Math.abs(pz) > localIz && py < gH) {
        const zWall = sz * (hl - re);
        const depth = Math.abs(pz) - Math.abs(zWall);
        if (depth > -rad) {
          const dre = evalReDeriv(ax);
          const gx = sx * dre;
          const gz = sz * 1.0;
          const gLen = Math.hypot(gx, gz) || 1;
          const nx = -gx / gLen;
          const nz = -gz / gLen;
          const pen = depth + rad;
          if (pen > 0) {
            pos.x += nx * pen * 0.65;
            pos.z += nz * pen;
            const vn = vel.x * nx + vel.z * nz;
            if (vn < 0) {
              impactSpeed = Math.max(impactSpeed, -vn);
              const j = -(1 + restitution) * vn;
              vel.x += nx * j;
              vel.z += nz * j;
            }
            outNx = nx; outNy = 0; outNz = nz;
            hitWall = true;
            continue;
          }
        }
      }
    }

    // Standard analytical rounded-box dome shell
    const cx = clamp(pos.x, -ix, ix);
    const cy = clamp(pos.y - hh, -iy, iy) + hh;
    const cz = clamp(pos.z, -iz, iz);
    const dx = pos.x - cx;
    const dy = pos.y - cy;
    const dz = pos.z - cz;
    const dist = Math.hypot(dx, dy, dz);
    const maxDist = Math.max(0.05, R - rad);

    if (dist > maxDist) {
      const inv = 1 / dist;
      const nx = -dx * inv;
      const ny = -dy * inv;
      const nz = -dz * inv;
      pos.x = cx - nx * maxDist;
      pos.y = cy - ny * maxDist;
      pos.z = cz - nz * maxDist;

      const vn = vel.x * nx + vel.y * ny + vel.z * nz;
      if (vn < 0) {
        impactSpeed = Math.max(impactSpeed, -vn);
        const j = -(1 + restitution) * vn;
        vel.x += nx * j;
        vel.y += ny * j;
        vel.z += nz * j;
      }
      outNx = nx; outNy = ny; outNz = nz;
      if (ny > 0.92 && Math.abs(pos.x) <= ix + 0.4 && Math.abs(pos.z) <= iz + 0.4) {
        hitFloor = true;
      } else {
        hitWall = true;
      }
    }
  }

  // Hard flat pitch floor clamp (ball NEVER sinks under y=0!)
  if (pos.y <= rad + 0.04) {
    if (pos.y < rad) pos.y = rad;
    if (vel.y < 0) {
      impactSpeed = Math.max(impactSpeed, -vel.y);
      vel.y = -vel.y * restitution;
    }
    if (Math.abs(pos.x) <= ix + 0.5 && Math.abs(pos.z) <= iz + 0.5) {
      hitFloor = true;
      outNx = 0; outNy = 1; outNz = 0;
    }
  }

  return { hitFloor, hitWall, impactSpeed, nx: outNx, ny: outNy, nz: outNz };
}

// ----------------------------------------------------------------------------
// 4. AUTHORITATIVE ROOM & 60HZ SIMULATION ENGINE
// ----------------------------------------------------------------------------
let nextClientId = 1;
const rooms = new Map(); // code -> Room

function generateRoomCode() {
  for (let attempt = 0; attempt < 50; attempt++) {
    let code = '';
    for (let i = 0; i < 4; i++) {
      code += ROOM_CODE_CHARS[Math.floor(Math.random() * ROOM_CODE_CHARS.length)];
    }
    if (!rooms.has(code)) return code;
  }
  return 'X' + String(Date.now()).slice(-3);
}

function makeVec(x = 0, y = 0, z = 0) {
  return { x, y, z };
}

function dist3(a, b) {
  return Math.hypot(a.x - b.x, a.y - b.y, a.z - b.z);
}

class Room {
  constructor(code, presetKey, hostCfg) {
    this.code = code;
    this.presetKey = ARENA_PRESETS[presetKey] ? presetKey : '2v2';
    this.cfg = sanitizeCfg(Object.assign({}, ARENA_PRESETS[this.presetKey], hostCfg || {}));
    this.clients = new Map(); // id -> PlayerState
    this.hostId = null;
    this.emptySince = 0;

    // Match state: 'lobby' | 'countdown' | 'play' | 'celebrating' | 'overtime' | 'ended'
    this.phase = 'lobby';
    this.prevPlayPhase = 'play';
    this.scores = { rust: 0, arc: 0 };
    this.matchTime = MATCH_REGULATION_SEC;
    this.otRound = 0;
    this.phaseTimer = 0;
    this.countdownStep = 3;
    this.lastScorerTeam = null;
    this.lastTouchId = null;
    this.winner = null;

    this.balls = [];
    this.pulses = [];
    this.pendingFx = [];
    this.nextPulseId = 1;
    this.tick = 0;
    this.snapAccum = 0;

    this.resetBalls(false);
  }

  playerCount() {
    return this.clients.size;
  }

  pickAutoTeam() {
    let rust = 0, arc = 0;
    for (const p of this.clients.values()) {
      if (p.team === 'rust') rust++;
      else arc++;
    }
    return rust <= arc ? 'rust' : 'arc';
  }

  getSpawnPos(team, slotIdx) {
    const cfg = this.cfg;
    const zSign = team === 'rust' ? -1 : 1;
    const lanes = [0, -14, 14, -28, 28];
    const row = Math.floor(slotIdx / 2);
    const x = lanes[slotIdx % lanes.length] * (cfg.arenaHalfW / 84);
    const baseDist = Math.min(cfg.arenaHalfL * 0.44, 52.0);
    const z = zSign * (baseDist + row * 12.0);
    return { x: clamp(x, -cfg.arenaHalfW + 14, cfg.arenaHalfW - 14), y: cfg.mechRadius, z };
  }

  addPlayer(ws, name, prefTeam) {
    const team = (prefTeam === 'rust' || prefTeam === 'arc') ? prefTeam : this.pickAutoTeam();
    let slot = 0;
    for (const p of this.clients.values()) {
      if (p.team === team) slot++;
    }
    const spawn = this.getSpawnPos(team, slot);
    const p = {
      id: ws.id,
      ws,
      name: sanitizeName(name, `SCRAP-${ws.id}`),
      team,
      pos: makeVec(spawn.x, spawn.y, spawn.z),
      vel: makeVec(),
      yaw: team === 'rust' ? 0 : Math.PI,
      onGround: true,
      onFlatFloor: true,
      groundNormal: makeVec(0, 1, 0),
      wallNormal: makeVec(0, 0, 1),
      wallContactTimer: 0,
      coyoteTimer: 0,
      jumpBufferTimer: 0,
      jumpHeld: false,
      isJumpRising: false,
      canDoubleJump: true,
      doubleJumpUsed: false,
      airKicksLeft: this.cfg.maxAirKicks,
      kickGroundGuard: 0,
      heat: 0,
      overheatMode: 'none', // 'none' | 'soft' | 'hard'
      cooling: false,
      thrusterBurstTimer: 0,
      lungeTimer: 0,
      lungeDir: makeVec(0, 0, team === 'rust' ? 1 : -1),
      punchAnim: 0,
      kickAnim: 0,
      moveCd: 0,
      // Latest input snapshot from client
      input: { seq: 0, wx: 0, wz: 0, sp: false, jh: false, aimYaw: team === 'rust' ? 0 : Math.PI },
      inputQueue: []
    };
    this.clients.set(ws.id, p);
    this.emptySince = 0;
    if (!this.hostId) this.hostId = ws.id;
    ws.room = this;
    this.broadcastRoster();
    return p;
  }

  removePlayer(clientId) {
    this.clients.delete(clientId);
    if (this.clients.size === 0) {
      this.hostId = null;
      this.emptySince = Date.now();
      return;
    }
    if (this.hostId === clientId) {
      this.hostId = this.clients.keys().next().value;
    }
    this.broadcastRoster();
  }

  resetBalls(doubleChaos) {
    const r = doubleChaos ? round2(this.cfg.ballRadius * OT_BALL_SCALE) : this.cfg.ballRadius;
    if (doubleChaos) {
      const sep = Math.max(12, r * 1.9);
      this.balls = [
        { id: 1, pos: makeVec(-sep, r + 5.5, 0), vel: makeVec(-2, 4, 0), angVel: makeVec(), r, bounceCd: 0 },
        { id: 2, pos: makeVec( sep, r + 5.5, 0), vel: makeVec( 2, 4, 0), angVel: makeVec(), r, bounceCd: 0 }
      ];
    } else {
      this.balls = [
        { id: 1, pos: makeVec(0, r + 4.5, 0), vel: makeVec(), angVel: makeVec(), r, bounceCd: 0 }
      ];
    }
    this.pulses = [];
  }

  resetPlayersToKickoff() {
    let rustIdx = 0, arcIdx = 0;
    for (const p of this.clients.values()) {
      const slot = p.team === 'rust' ? rustIdx++ : arcIdx++;
      const sp = this.getSpawnPos(p.team, slot);
      p.pos = makeVec(sp.x, sp.y, sp.z);
      p.vel = makeVec();
      p.yaw = p.team === 'rust' ? 0 : Math.PI;
      p.heat = 0;
      p.overheatMode = 'none';
      p.cooling = false;
      p.airKicksLeft = this.cfg.maxAirKicks;
      p.canDoubleJump = true;
      p.doubleJumpUsed = false;
      p.kickGroundGuard = 0;
      p.lungeTimer = 0;
      p.thrusterBurstTimer = 0;
      p.punchAnim = 0;
      p.kickAnim = 0;
      p.moveCd = 0;
      p.onGround = true;
      p.onFlatFloor = true;
      p.isJumpRising = false;
      p.jumpBufferTimer = 0;
      p.inputQueue.length = 0;
    }
  }

  startMatch() {
    this.scores.rust = 0;
    this.scores.arc = 0;
    this.matchTime = MATCH_REGULATION_SEC;
    this.otRound = 0;
    this.winner = null;
    this.lastScorerTeam = null;
    this.prevPlayPhase = 'play';
    this.phase = 'countdown';
    this.phaseTimer = COUNTDOWN_SEC;
    this.countdownStep = 3;
    this.resetBalls(false);
    this.resetPlayersToKickoff();
    this.broadcast({ t: 'event', ev: 'match_start', preset: this.presetKey });
    this.broadcastRoster();
  }

  triggerKickoffReset(keepClock) {
    const chaos = this.otRound > 0;
    this.resetBalls(chaos);
    this.resetPlayersToKickoff();
    if (!keepClock) {
      this.scores.rust = 0;
      this.scores.arc = 0;
      this.matchTime = MATCH_REGULATION_SEC;
      this.otRound = 0;
      this.winner = null;
      this.prevPlayPhase = 'play';
    }
    this.phase = this.clients.size > 0 && keepClock ? 'countdown' : (this.phase === 'lobby' ? 'lobby' : 'countdown');
    this.phaseTimer = this.phase === 'countdown' ? COUNTDOWN_SEC : 0;
    this.countdownStep = 3;
    this.broadcast({ t: 'event', ev: 'kickoff_reset', chaos: this.otRound > 0 });
  }

  setPreset(presetKey, hostCfg) {
    const key = ARENA_PRESETS[presetKey] ? presetKey : '2v2';
    this.presetKey = key;
    const preset = ARENA_PRESETS[key];
    // Preserve host gameplay physics while snapping arena geometry to chosen preset
    this.cfg = sanitizeCfg(Object.assign({}, this.cfg, hostCfg || {}, {
      arenaHalfW: preset.halfW,
      arenaHalfL: preset.halfL,
      arenaHeight: preset.height,
      cornerRadius: preset.cornerR,
      goalWidth: preset.goalW,
      goalHeight: preset.goalH,
      goalDepth: preset.goalD
    }));
    this.resetBalls(this.otRound > 0);
    this.resetPlayersToKickoff();
    this.broadcast({ t: 'event', ev: 'preset_changed', preset: this.presetKey, cfg: this.cfg });
    this.broadcastRoster();
  }

  emitFx(kind, pid, x, y, z, dx = 0, dy = 0, dz = 0, extra = 0) {
    this.pendingFx.push({
      k: kind,
      p: pid,
      x: round2(x), y: round2(y), z: round2(z),
      dx: round2(dx), dy: round2(dy), dz: round2(dz),
      v: round2(extra)
    });
  }

  getRosterPayload() {
    const list = [];
    for (const p of this.clients.values()) {
      list.push({ id: p.id, name: p.name, team: p.team, host: p.id === this.hostId });
    }
    return list;
  }

  broadcast(obj) {
    for (const p of this.clients.values()) {
      p.ws.sendJson(obj);
    }
  }

  broadcastRoster() {
    this.broadcast({
      t: 'roster',
      code: this.code,
      preset: this.presetKey,
      hostId: this.hostId,
      phase: this.phase,
      players: this.getRosterPayload()
    });
  }

  addHeat(p, amount) {
    p.heat = Math.min(120.0, p.heat + amount);
    if (p.heat > this.cfg.hardLimit) {
      if (p.overheatMode !== 'hard') {
        p.overheatMode = 'hard';
        p.cooling = true;
        this.emitFx('overheat', p.id, p.pos.x, p.pos.y + 1.0, p.pos.z, 0, 1, 0, 1);
      }
    } else if (p.heat > this.cfg.softLimit) {
      if (p.overheatMode === 'none') {
        p.overheatMode = 'soft';
      }
    }
  }

  getAimDir(p, maxAssistDist = 42) {
    let ax = Math.sin(p.yaw);
    let az = Math.cos(p.yaw);
    const len = Math.hypot(ax, az) || 1;
    ax /= len; az /= len;
    // Pick nearest ball inside assist cone
    let bestD = maxAssistDist;
    let bxBest = ax, bzBest = az, found = false;
    for (let i = 0; i < this.balls.length; i++) {
      const b = this.balls[i];
      const dx = b.pos.x - p.pos.x;
      const dz = b.pos.z - p.pos.z;
      const fd = Math.hypot(dx, dz);
      if (fd > 0.25 && fd < bestD) {
        const bx = dx / fd;
        const bz = dz / fd;
        if (ax * bx + az * bz > 0.50) {
          bestD = fd;
          bxBest = bx;
          bzBest = bz;
          found = true;
        }
      }
    }
    return found ? { x: bxBest, z: bzBest } : { x: ax, z: az };
  }

  tryStrikeBalls(p, reach, impulse, upBoost, fxKind) {
    let hitAny = false;
    for (let i = 0; i < this.balls.length; i++) {
      const b = this.balls[i];
      const d = dist3(p.pos, b.pos);
      if (d > reach + b.r) continue;
      let hx = b.pos.x - p.pos.x;
      let hy = b.pos.y - p.pos.y;
      let hz = b.pos.z - p.pos.z;
      const hLen = Math.hypot(hx, hy, hz) || 1;
      hx /= hLen; hy /= hLen; hz /= hLen;
      if (Math.abs(hy) < 0.2) {
        hy = 0.08;
        const nLen = Math.hypot(hx, hy, hz) || 1;
        hx /= nLen; hy /= nLen; hz /= nLen;
      }
      b.vel.x += hx * impulse;
      b.vel.y += hy * impulse + upBoost;
      b.vel.z += hz * impulse;
      b.angVel.x += (Math.random() - 0.5) * 8;
      b.angVel.y += (Math.random() - 0.5) * 6;
      b.angVel.z += (Math.random() - 0.5) * 8;
      this.lastTouchId = p.id;
      hitAny = true;
      this.emitFx('hit', p.id, (p.pos.x + b.pos.x) * 0.5, (p.pos.y + b.pos.y) * 0.5, (p.pos.z + b.pos.z) * 0.5, hx, hy, hz, fxKind === 'lunge' ? 2 : (fxKind === 'punch' ? 1 : 0));
    }
    return hitAny;
  }

  processAction(p, act) {
    if (this.phase === 'countdown' || this.phase === 'ended') return;
    const cfg = this.cfg;

    if (act === 'jump_start') {
      p.jumpBufferTimer = 0.14;
      p.jumpHeld = true;
      return;
    }
    if (act === 'jump_end') {
      p.jumpHeld = false;
      if (p.isJumpRising && p.vel.y > 10.0 && p.lungeTimer <= 0 && p.kickAnim <= 0 && !p.doubleJumpUsed) {
        p.vel.y *= cfg.jumpCutMult;
        p.isJumpRising = false;
      }
      return;
    }
    if (act === 'cool') {
      if (p.overheatMode === 'hard') return;
      if (p.cooling) {
        p.cooling = false;
        return;
      }
      if (p.heat < 2) return;
      p.cooling = true;
      this.emitFx('cool', p.id, p.pos.x, p.pos.y + 0.9, p.pos.z);
      return;
    }

    if (p.overheatMode === 'hard' || p.cooling || p.moveCd > 0) return;

    if (act === 'kick') {
      // Exact v2 rule: EVERY kick (even grounded first launch!) counts toward 3-kick cap
      if (p.airKicksLeft <= 0) return;
      const wasGrounded = p.onFlatFloor;
      p.airKicksLeft--;
      p.kickGroundGuard = 0.16;
      p.kickAnim = 0.24;
      p.moveCd = 0.16;
      p.isJumpRising = false;
      p.thrusterBurstTimer = 0.22;
      this.addHeat(cfg.kickHeatCost);

      const aim = this.getAimDir(p, 40);
      if (wasGrounded) {
        p.vel.y = Math.max(p.vel.y, cfg.kickSelfUpGround);
        p.onGround = false;
        p.onFlatFloor = false;
      } else {
        p.vel.y = Math.max(cfg.kickSelfUpAir, p.vel.y * 0.35 + cfg.kickSelfUpAir * 0.65);
      }
      p.vel.x += aim.x * cfg.kickSelfFwd;
      p.vel.z += aim.z * cfg.kickSelfFwd;
      const hit = this.tryStrikeBalls(p, cfg.kickReach, cfg.kickBallImpulse, cfg.kickUpBoost, 'kick');
      this.emitFx('kick', p.id, p.pos.x, p.pos.y, p.pos.z, aim.x, 0, aim.z, hit ? 1 : 0);
      return;
    }

    if (act === 'punch') {
      p.punchAnim = 0.38;
      p.moveCd = 0.16;
      this.addHeat(cfg.punchHeatCost);
      const aim = this.getAimDir(p, 28);
      p.vel.x += aim.x * 9.5;
      p.vel.z += aim.z * 9.5;
      const hit = this.tryStrikeBalls(p, cfg.punchReach, cfg.punchBallImpulse, cfg.punchUpBoost, 'punch');
      this.emitFx('punch', p.id, p.pos.x, p.pos.y + 1.4, p.pos.z, aim.x, 0, aim.z, hit ? 1 : 0);
      return;
    }

    if (act === 'lunge') {
      if (p.heat > cfg.lungeMaxHeatAllowed) return;
      const aim = this.getAimDir(p, 46);
      p.lungeDir.x = aim.x; p.lungeDir.y = 0; p.lungeDir.z = aim.z;
      p.lungeTimer = cfg.lungeDuration;
      p.moveCd = 0.26;
      p.isJumpRising = false;
      p.thrusterBurstTimer = 0.30;
      p.vel.x = aim.x * cfg.lungeSpeed;
      p.vel.z = aim.z * cfg.lungeSpeed;
      p.vel.y = Math.max(p.vel.y, 7.2);
      this.addHeat(cfg.lungeHeatCost);
      this.emitFx('lunge', p.id, p.pos.x, p.pos.y, p.pos.z, aim.x, 0, aim.z, 1);
      return;
    }

    if (act === 'pulse') {
      p.moveCd = 0.18;
      this.addHeat(cfg.pulseHeatCost);
      const aim = this.getAimDir(p, 65);
      let dx = aim.x, dy = 0, dz = aim.z;
      // Subtle 3D pitch assist toward nearest ball inside narrow forward cone
      for (let i = 0; i < this.balls.length; i++) {
        const b = this.balls[i];
        const rx = b.pos.x - p.pos.x;
        const ry = b.pos.y - (p.pos.y + p.cfgEyeY || p.pos.y + 3.4);
        const rz = b.pos.z - p.pos.z;
        const rLen = Math.hypot(rx, ry, rz);
        const fLen = Math.hypot(rx, rz);
        if (rLen > 0.5 && rLen < 72 && fLen > 0.2) {
          if ((rx / fLen) * aim.x + (rz / fLen) * aim.z > 0.65) {
            dx = rx / rLen; dy = ry / rLen; dz = rz / rLen;
            break;
          }
        }
      }
      const eyeY = p.pos.y + cfg.mechRadius * 1.18;
      const ox = p.pos.x + dx * (cfg.mechRadius + 0.9);
      const oy = eyeY + dy * 1.2;
      const oz = p.pos.z + dz * (cfg.mechRadius + 0.9);
      this.pulses.push({
        id: this.nextPulseId++,
        ownerId: p.id,
        pos: makeVec(ox, oy, oz),
        vel: makeVec(dx * cfg.pulseSpeed, dy * cfg.pulseSpeed, dz * cfg.pulseSpeed),
        life: 1.1
      });
      this.emitFx('pulse', p.id, ox, oy, oz, dx, dy, dz, 1);
    }
  }

  triggerGoal(scoringTeam, ballPos) {
    if (this.phase !== 'play' && this.phase !== 'overtime') return;
    if (this.phase === 'play' || this.phase === 'overtime') {
      this.prevPlayPhase = this.phase;
    }
    this.scores[scoringTeam]++;
    this.lastScorerTeam = scoringTeam;
    this.phase = 'celebrating';
    this.phaseTimer = GOAL_CELEBRATION_SEC;

    // Knockback shockwave from scoring net (zero health bars!)
    for (const p of this.clients.values()) {
      let kx = p.pos.x - ballPos.x;
      let ky = p.pos.y - ballPos.y;
      let kz = p.pos.z - ballPos.z;
      const kLen = Math.hypot(kx, ky, kz);
      if (kLen < 0.05) { kx = 0; ky = 0.35; kz = scoringTeam === 'rust' ? -1 : 1; }
      else { kx /= kLen; ky /= kLen; kz /= kLen; }
      p.vel.x += kx * 44;
      p.vel.y = Math.max(p.vel.y + ky * 22, 20);
      p.vel.z += kz * 44;
      p.lungeTimer = 0;
    }

    this.broadcast({
      t: 'event',
      ev: 'goal',
      team: scoringTeam,
      rust: this.scores.rust,
      arc: this.scores.arc,
      x: round2(ballPos.x),
      y: round2(ballPos.y),
      z: round2(ballPos.z),
      ot: this.otRound > 0
    });
  }

  step(dt) {
    this.tick++;
    const cfg = this.cfg;

    // Phase timers & Regulation -> Double-Ball Chaos Overtime flow
    if (this.phase === 'celebrating') {
      this.phaseTimer -= dt;
      if (this.phaseTimer <= 0) {
        this.resetBalls(this.otRound > 0);
        this.resetPlayersToKickoff();
        this.phase = 'countdown';
        this.phaseTimer = COUNTDOWN_SEC;
        this.countdownStep = 3;
        this.broadcast({ t: 'event', ev: 'kickoff_reset', chaos: this.otRound > 0 });
      }
    } else if (this.phase === 'countdown') {
      this.phaseTimer -= dt;
      const step = Math.ceil(this.phaseTimer / (COUNTDOWN_SEC / 3));
      if (step < this.countdownStep && step >= 1) {
        this.countdownStep = step;
        this.broadcast({ t: 'event', ev: 'countdown', n: step });
      }
      if (this.phaseTimer <= 0) {
        this.phase = this.otRound > 0 ? 'overtime' : 'play';
        this.broadcast({ t: 'event', ev: 'go', ot: this.otRound > 0, round: this.otRound });
      }
    } else if (this.phase === 'play' || this.phase === 'overtime') {
      this.matchTime = Math.max(0, this.matchTime - dt);
      if (this.matchTime <= 0) {
        if (this.scores.rust === this.scores.arc) {
          // Blueprint rule: NO GOLDEN GOAL -> DOUBLE-BALL CHAOS OVERTIME!
          this.otRound++;
          this.matchTime = this.otRound === 1 ? OT_FIRST_ROUND_SEC : OT_REPEAT_ROUND_SEC;
          this.resetBalls(true);
          this.resetPlayersToKickoff();
          this.phase = 'countdown';
          this.phaseTimer = COUNTDOWN_SEC;
          this.countdownStep = 3;
          this.broadcast({
            t: 'event',
            ev: 'overtime_start',
            round: this.otRound,
            duration: this.matchTime
          });
        } else {
          this.phase = 'ended';
          this.winner = this.scores.rust > this.scores.arc ? 'rust' : 'arc';
          this.broadcast({
            t: 'event',
            ev: 'match_end',
            winner: this.winner,
            rust: this.scores.rust,
            arc: this.scores.arc
          });
        }
      }
    }

    const simDt = this.phase === 'celebrating' ? dt * 0.28 : dt;
    const players = Array.from(this.clients.values());

    // Process per-player inputs & move triggers
    for (let i = 0; i < players.length; i++) {
      const p = players[i];
      if (p.moveCd > 0) p.moveCd = Math.max(0, p.moveCd - simDt);
      if (p.thrusterBurstTimer > 0) p.thrusterBurstTimer = Math.max(0, p.thrusterBurstTimer - simDt);
      if (p.coyoteTimer > 0) p.coyoteTimer -= simDt;
      if (p.jumpBufferTimer > 0) p.jumpBufferTimer -= simDt;
      if (p.wallContactTimer > 0) p.wallContactTimer -= simDt;
      if (p.kickGroundGuard > 0) p.kickGroundGuard -= simDt;
      if (p.punchAnim > 0) p.punchAnim = Math.max(0, p.punchAnim - simDt);
      if (p.kickAnim > 0) p.kickAnim = Math.max(0, p.kickAnim - simDt);

      // Flush queued discrete actions
      while (p.inputQueue.length > 0) {
        this.processAction(p, p.inputQueue.shift());
      }

      const canControl = (this.phase !== 'countdown' && this.phase !== 'ended') && !p.cooling && p.overheatMode !== 'hard';
      const inMag = Math.hypot(p.input.wx, p.input.wz);
      const wantSprint = inMag > 0.1 && p.input.sp;

      if (p.cooling || p.overheatMode === 'hard') {
        p.heat = Math.max(0, p.heat - cfg.quickCoolRate * simDt);
        if (p.heat <= 0.1) {
          p.heat = 0;
          p.cooling = false;
          p.overheatMode = 'none';
          this.emitFx('cooled', p.id, p.pos.x, p.pos.y + 1.0, p.pos.z);
        }
      } else {
        let buildingHeat = false;
        if (wantSprint && canControl) {
          this.addHeat(p, cfg.sprintHeatRate * simDt);
          buildingHeat = true;
        }
        // Variable jump / Wall jump / Full-power Double Jump (v6 1:1!)
        if (canControl && p.jumpBufferTimer > 0) {
          if (p.onGround || p.coyoteTimer > 0) {
            p.vel.y = Math.max(p.vel.y * 0.25, 0) + cfg.jumpVelocity;
            if (!p.onFlatFloor && p.groundNormal.y < 0.95) {
              p.vel.x += p.groundNormal.x * 8.5;
              p.vel.z += p.groundNormal.z * 8.5;
            }
            p.onGround = false;
            p.onFlatFloor = false;
            p.coyoteTimer = 0;
            p.jumpBufferTimer = 0;
            p.isJumpRising = true;
            p.canDoubleJump = true;
            p.doubleJumpUsed = false;
            p.thrusterBurstTimer = 0.20;
            this.addHeat(p, cfg.jumpHeatCost);
            buildingHeat = true;
            this.emitFx('jump', p.id, p.pos.x, p.pos.y, p.pos.z, 0, 1, 0, 0);
          } else if (p.wallContactTimer > 0) {
            p.vel.y = Math.max(p.vel.y, cfg.wallJumpUp);
            p.vel.x += p.wallNormal.x * cfg.wallJumpPush;
            p.vel.y += p.wallNormal.y * 4.0;
            p.vel.z += p.wallNormal.z * cfg.wallJumpPush;
            p.wallContactTimer = 0;
            p.jumpBufferTimer = 0;
            p.isJumpRising = true;
            p.thrusterBurstTimer = 0.20;
            this.addHeat(p, cfg.wallJumpHeatCost);
            buildingHeat = true;
            this.emitFx('jump', p.id, p.pos.x, p.pos.y, p.pos.z, p.wallNormal.x, p.wallNormal.y, p.wallNormal.z, 2);
          } else if (p.canDoubleJump) {
            // Exact v6 full-power double jump (never clipped by jumpCutMult!)
            p.vel.y = Math.max(p.vel.y, cfg.doubleJumpVel);
            if (inMag > 0.1) {
              p.vel.x += p.input.wx * 5.0;
              p.vel.z += p.input.wz * 5.0;
            }
            p.canDoubleJump = false;
            p.doubleJumpUsed = true;
            p.isJumpRising = false;
            p.jumpBufferTimer = 0;
            p.thrusterBurstTimer = 0.24;
            this.addHeat(p, cfg.doubleJumpHeatCost);
            buildingHeat = true;
            this.emitFx('jump', p.id, p.pos.x, p.pos.y, p.pos.z, 0, 1, 0, 1);
          }
        }
        if (!buildingHeat) {
          p.heat = Math.max(0, p.heat - cfg.passiveCoolRate * simDt);
          if (p.overheatMode === 'soft' && p.heat <= cfg.softLimit) {
            p.overheatMode = 'none';
          }
        }
      }
      if (p.vel.y <= 0) p.isJumpRising = false;

      const speedCap = p.overheatMode === 'soft' ? 0.90 : 1.0;

      if (p.lungeTimer > 0) {
        p.lungeTimer = Math.max(0, p.lungeTimer - simDt);
        p.vel.x = p.lungeDir.x * cfg.lungeSpeed * speedCap;
        p.vel.z = p.lungeDir.z * cfg.lungeSpeed * speedCap;
        if (this.tryStrikeBalls(p, cfg.mechRadius + 2.4, cfg.lungeBallImpulse, cfg.lungeUpBoost, 'lunge')) {
          p.lungeTimer = 0;
        }
      } else if (inMag > 0.05 && canControl) {
        const targetSpd = (wantSprint ? cfg.sprintSpeed : cfg.runSpeed) * speedCap;
        const accel = p.onGround ? cfg.groundAccel : cfg.airAccel;
        const dx = (p.input.wx / inMag) * targetSpd;
        const dz = (p.input.wz / inMag) * targetSpd;
        const blend = Math.min(1, accel * simDt / Math.max(10, targetSpd));
        p.vel.x += (dx - p.vel.x) * blend;
        p.vel.z += (dz - p.vel.z) * blend;
        const desiredYaw = Math.atan2(dx, dz);
        p.yaw += angleDiff(desiredYaw, p.yaw) * Math.min(1, simDt * 13);
      } else if (p.onGround) {
        const fric = Math.exp(-10 * simDt);
        p.vel.x *= fric;
        p.vel.z *= fric;
      }
    }

    // Sub-stepped rigid body simulation (players + balls + PvP knockback + C1 funnel dome)
    const substeps = cfg.substeps;
    const subDt = simDt / substeps;
    const contactFlags = players.map(() => ({
      flat: false, slope: false, steep: false,
      snx: 0, sny: 1, snz: 0, wnx: 0, wny: 0, wnz: 0
    }));

    for (let s = 0; s < substeps; s++) {
      // Players integrate & resolve cage
      for (let i = 0; i < players.length; i++) {
        const p = players[i];
        const grav = p.vel.y < 0 ? cfg.gravity * cfg.fallGravityMult : cfg.gravity;
        p.vel.y -= grav * subDt;
        const mDrag = Math.max(0, 1 - cfg.mechAirDrag * subDt);
        p.vel.x *= mDrag;
        p.vel.z *= mDrag;
        p.pos.x += p.vel.x * subDt;
        p.pos.y += p.vel.y * subDt;
        p.pos.z += p.vel.z * subDt;

        const mHit = resolveCageCollision(p.pos, p.vel, cfg.mechRadius, 0.0, false, cfg);
        const cf = contactFlags[i];
        if (mHit.hitFloor) {
          cf.flat = true;
        } else if (mHit.hitWall) {
          if (mHit.ny > 0.42) {
            cf.slope = true;
            cf.snx = mHit.nx; cf.sny = mHit.ny; cf.snz = mHit.nz;
          } else {
            cf.steep = true;
            cf.wnx = mHit.nx; cf.wny = mHit.ny; cf.wnz = mHit.nz;
          }
        }
      }

      // Elastic Player-vs-Player knockback collisions (zero health bars!)
      const minPP = cfg.mechRadius * 2.0;
      for (let i = 0; i < players.length; i++) {
        for (let j = i + 1; j < players.length; j++) {
          const a = players[i];
          const b = players[j];
          const dx = b.pos.x - a.pos.x;
          const dy = b.pos.y - a.pos.y;
          const dz = b.pos.z - a.pos.z;
          const d = Math.hypot(dx, dy, dz);
          if (d > 0.001 && d < minPP) {
            const nx = dx / d, ny = dy / d, nz = dz / d;
            const overlap = (minPP - d) * 0.5;
            a.pos.x -= nx * overlap; a.pos.y -= ny * overlap; a.pos.z -= nz * overlap;
            b.pos.x += nx * overlap; b.pos.y += ny * overlap; b.pos.z += nz * overlap;

            const rvx = b.vel.x - a.vel.x;
            const rvy = b.vel.y - a.vel.y;
            const rvz = b.vel.z - a.vel.z;
            const vn = rvx * nx + rvy * ny + rvz * nz;
            if (vn < 0) {
              const boostA = a.lungeTimer > 0 ? 1.85 : 1.0;
              const boostB = b.lungeTimer > 0 ? 1.85 : 1.0;
              const imp = -1.25 * vn;
              a.vel.x -= nx * imp * (0.55 * boostB);
              a.vel.y -= ny * imp * 0.25;
              a.vel.z -= nz * imp * (0.55 * boostB);
              b.vel.x += nx * imp * (0.55 * boostA);
              b.vel.y += ny * imp * 0.25;
              b.vel.z += nz * imp * (0.55 * boostA);
              if (imp > 14) {
                this.emitFx('clash', 0, (a.pos.x + b.pos.x) * 0.5, (a.pos.y + b.pos.y) * 0.5, (a.pos.z + b.pos.z) * 0.5, nx, ny, nz, 1);
              }
            }
          }
        }
      }

      // Balls integrate, collide with cage & players, and collide with each other (in Chaos OT!)
      for (let bi = 0; bi < this.balls.length; bi++) {
        const b = this.balls[bi];
        if (b.bounceCd > 0) b.bounceCd -= subDt;
        b.vel.y -= cfg.ballGravity * subDt;
        const bDrag = Math.max(0, 1 - cfg.ballAirDrag * subDt);
        b.vel.x *= bDrag; b.vel.y *= bDrag; b.vel.z *= bDrag;
        b.pos.x += b.vel.x * subDt;
        b.pos.y += b.vel.y * subDt;
        b.pos.z += b.vel.z * subDt;

        const bHit = resolveCageCollision(b.pos, b.vel, b.r, cfg.ballRestitution, true, cfg);
        if (bHit.hitFloor && Math.abs(b.vel.y) < 1.9) b.vel.y = 0;
        if ((bHit.hitFloor || bHit.hitWall) && bHit.impactSpeed > 4.5 && b.bounceCd <= 0) {
          b.bounceCd = 0.08;
          this.emitFx('bounce', 0, b.pos.x, b.pos.y, b.pos.z, 0, 1, 0, Math.min(80, bHit.impactSpeed));
        }
        if (bHit.hitFloor) {
          const rf = Math.max(0, 1 - cfg.ballGroundFriction * subDt);
          b.vel.x *= rf; b.vel.z *= rf;
          b.angVel.x = b.vel.z / b.r;
          b.angVel.z = -b.vel.x / b.r;
          b.angVel.y *= Math.max(0, 1 - 1.5 * subDt);
        } else if (bHit.hitWall && bHit.impactSpeed > 4.0) {
          b.angVel.x = b.vel.z / b.r;
          b.angVel.z = -b.vel.x / b.r;
        }

        // Player body vs ball
        const minPB = cfg.mechRadius + b.r;
        for (let i = 0; i < players.length; i++) {
          const p = players[i];
          const dx = b.pos.x - p.pos.x;
          const dy = b.pos.y - p.pos.y;
          const dz = b.pos.z - p.pos.z;
          const d = Math.hypot(dx, dy, dz);
          if (d > 0.001 && d < minPB) {
            const nx = dx / d, ny = dy / d, nz = dz / d;
            const overlap = minPB - d;
            b.pos.x += nx * overlap * 0.72; b.pos.y += ny * overlap * 0.72; b.pos.z += nz * overlap * 0.72;
            p.pos.x -= nx * overlap * 0.28; p.pos.y -= ny * overlap * 0.28; p.pos.z -= nz * overlap * 0.28;
            const vn = (b.vel.x - p.vel.x) * nx + (b.vel.y - p.vel.y) * ny + (b.vel.z - p.vel.z) * nz;
            if (vn < 0) {
              const j = -1.65 * vn;
              b.vel.x += nx * j * 0.85; b.vel.y += ny * j * 0.85 + 1.4; b.vel.z += nz * j * 0.85;
              p.vel.x -= nx * j * 0.15; p.vel.y -= ny * j * 0.15; p.vel.z -= nz * j * 0.15;
              this.lastTouchId = p.id;
            }
          }
        }
      }

      // Ball-vs-Ball collision during Double-Ball Chaos Overtime
      if (this.balls.length > 1) {
        const a = this.balls[0], b = this.balls[1];
        const minBB = a.r + b.r;
        const dx = b.pos.x - a.pos.x;
        const dy = b.pos.y - a.pos.y;
        const dz = b.pos.z - a.pos.z;
        const d = Math.hypot(dx, dy, dz);
        if (d > 0.001 && d < minBB) {
          const nx = dx / d, ny = dy / d, nz = dz / d;
          const overlap = (minBB - d) * 0.5;
          a.pos.x -= nx * overlap; a.pos.y -= ny * overlap; a.pos.z -= nz * overlap;
          b.pos.x += nx * overlap; b.pos.y += ny * overlap; b.pos.z += nz * overlap;
          const vn = (b.vel.x - a.vel.x) * nx + (b.vel.y - a.vel.y) * ny + (b.vel.z - a.vel.z) * nz;
          if (vn < 0) {
            const j = -0.92 * vn;
            a.vel.x -= nx * j; a.vel.y -= ny * j; a.vel.z -= nz * j;
            b.vel.x += nx * j; b.vel.y += ny * j; b.vel.z += nz * j;
          }
        }
      }
    }

    // Apply accumulated contact flags once per frame
    for (let i = 0; i < players.length; i++) {
      const p = players[i];
      const cf = contactFlags[i];
      if (cf.flat) {
        p.onGround = true;
        p.onFlatFloor = true;
        p.groundNormal = makeVec(0, 1, 0);
        p.coyoteTimer = 0.13;
        p.isJumpRising = false;
        p.canDoubleJump = true;
        p.doubleJumpUsed = false;
        if (p.kickGroundGuard <= 0) {
          p.airKicksLeft = cfg.maxAirKicks;
        }
      } else if (cf.slope) {
        p.onGround = true;
        p.onFlatFloor = false;
        p.groundNormal = makeVec(cf.snx, cf.sny, cf.snz);
        p.coyoteTimer = 0.13;
        p.isJumpRising = false;
        p.canDoubleJump = true;
        p.doubleJumpUsed = false;
      } else {
        p.onGround = false;
        p.onFlatFloor = false;
        if (cf.steep) {
          p.wallNormal = makeVec(cf.wnx, cf.wny, cf.wnz);
          p.wallContactTimer = 0.20;
        }
      }
    }

    // Update pulse projectiles (subtle ranged trajectory nudge)
    for (let i = this.pulses.length - 1; i >= 0; i--) {
      const pr = this.pulses[i];
      pr.life -= simDt;
      pr.pos.x += pr.vel.x * simDt;
      pr.pos.y += pr.vel.y * simDt;
      pr.pos.z += pr.vel.z * simDt;
      for (let bi = 0; bi < this.balls.length; bi++) {
        const b = this.balls[bi];
        if (dist3(pr.pos, b.pos) < b.r + 1.4) {
          const vLen = Math.hypot(pr.vel.x, pr.vel.y, pr.vel.z) || 1;
          b.vel.x += (pr.vel.x / vLen) * cfg.pulseNudge;
          b.vel.y += (pr.vel.y / vLen) * cfg.pulseNudge + cfg.pulseUpBoost;
          b.vel.z += (pr.vel.z / vLen) * cfg.pulseNudge;
          this.emitFx('pulse_hit', pr.ownerId, pr.pos.x, pr.pos.y, pr.pos.z, pr.vel.x / vLen, pr.vel.y / vLen, pr.vel.z / vLen, 1);
          pr.life = 0;
          break;
        }
      }
      if (pr.life <= 0 || Math.abs(pr.pos.x) > cfg.arenaHalfW + 12 || Math.abs(pr.pos.z) > cfg.arenaHalfL + 20) {
        this.pulses.splice(i, 1);
      }
    }

    // Check Goal Scoring across ALL active balls
    const gHW = Math.min(cfg.goalWidth * 0.5, cfg.arenaHalfW - cfg.cornerRadius - 0.5);
    const gH = Math.min(cfg.goalHeight, cfg.arenaHeight - cfg.cornerRadius - 0.5);
    for (let bi = 0; bi < this.balls.length; bi++) {
      const b = this.balls[bi];
      if (Math.abs(b.pos.x) < gHW && b.pos.y < gH) {
        const pastArc = b.pos.z > cfg.arenaHalfL + b.r * 0.4;
        const pastRust = b.pos.z < -(cfg.arenaHalfL + b.r * 0.4);
        if (pastArc || pastRust) {
          if (this.phase === 'lobby') {
            this.emitFx('hit', 0, b.pos.x, b.pos.y, b.pos.z, 0, 1, 0, 2);
            this.resetBalls(false);
            break;
          } else if (this.phase === 'play' || this.phase === 'overtime') {
            this.triggerGoal(pastArc ? 'rust' : 'arc', b.pos);
            break;
          }
        }
      }
    }

    // Broadcast compact 25Hz snapshot (PRIVACY-ENFORCED: Heat only in personal `you` block!)
    this.snapAccum += dt;
    if (this.snapAccum >= SNAPSHOT_INTERVAL) {
      this.snapAccum -= SNAPSHOT_INTERVAL;
      this.sendSnapshots();
    }
  }

  sendSnapshots() {
    if (this.clients.size === 0) return;

    const sharedPlayers = [];
    for (const p of this.clients.values()) {
      sharedPlayers.push({
        i: p.id,
        n: p.name,
        tm: p.team === 'rust' ? 0 : 1,
        x: round2(p.pos.x), y: round2(p.pos.y), z: round2(p.pos.z),
        vx: round2(p.vel.x), vy: round2(p.vel.y), vz: round2(p.vel.z),
        yw: round3(p.yaw),
        g: p.onGround ? 1 : 0,
        l: p.lungeTimer > 0 ? 1 : 0,
        tb: p.thrusterBurstTimer > 0 ? 1 : 0,
        c: (p.cooling || p.overheatMode === 'hard') ? 1 : 0,
        pa: round2(p.punchAnim),
        ka: round2(p.kickAnim)
        // NOTE: Heat, airKicksLeft, doubleJump state intentionally OMITTED for privacy!
      });
    }

    const ballsPayload = this.balls.map((b) => ({
      id: b.id,
      r: round2(b.r),
      x: round2(b.pos.x), y: round2(b.pos.y), z: round2(b.pos.z),
      vx: round2(b.vel.x), vy: round2(b.vel.y), vz: round2(b.vel.z),
      ax: round2(b.angVel.x), ay: round2(b.angVel.y), az: round2(b.angVel.z)
    }));

    const fxPayload = this.pendingFx.length > 0 ? this.pendingFx.splice(0, this.pendingFx.length) : [];
    const now = Date.now();

    for (const p of this.clients.values()) {
      p.ws.sendJson({
        t: 's',
        tk: this.tick,
        ts: now,
        ph: this.phase,
        mt: round2(this.matchTime),
        ot: this.otRound,
        sr: this.scores.rust,
        sa: this.scores.arc,
        b: ballsPayload,
        pl: sharedPlayers,
        fx: fxPayload,
        // Private self-only state (never visible to any other player!)
        you: {
          ack: p.input.seq,
          h: round2(p.heat),
          om: p.overheatMode,
          co: p.cooling ? 1 : 0,
          ak: p.airKicksLeft,
          dj: p.canDoubleJump ? 1 : 0
        }
      });
    }
  }
}

// ----------------------------------------------------------------------------
// 5. MESSAGE ROUTER
// ----------------------------------------------------------------------------
function handleClientMessage(ws, msg) {
  switch (msg.t) {
    case 'ping': {
      ws.sendJson({ t: 'pong', c: msg.c || 0, s: Date.now() });
      return;
    }

    case 'create': {
      if (rooms.size >= MAX_ROOMS) {
        ws.sendJson({ t: 'err', msg: 'Server room limit reached.' });
        return;
      }
      if (ws.room) {
        ws.room.removePlayer(ws.id);
        ws.room = null;
      }
      const code = generateRoomCode();
      const presetKey = ARENA_PRESETS[msg.preset] ? msg.preset : '2v2';
      const room = new Room(code, presetKey, msg.cfg);
      rooms.set(code, room);
      const p = room.addPlayer(ws, msg.name, msg.team);
      ws.sendJson({
        t: 'joined',
        youId: p.id,
        team: p.team,
        code: room.code,
        hostId: room.hostId,
        preset: room.presetKey,
        cfg: room.cfg,
        phase: room.phase,
        players: room.getRosterPayload()
      });
      return;
    }

    case 'join': {
      const code = normalizeCode(msg.code);
      const room = rooms.get(code);
      if (!room) {
        ws.sendJson({ t: 'err', msg: `Room "${code}" not found.` });
        return;
      }
      if (room.playerCount() >= MAX_PLAYERS_PER_ROOM) {
        ws.sendJson({ t: 'err', msg: `Room ${code} is full (8/8).` });
        return;
      }
      if (ws.room) {
        ws.room.removePlayer(ws.id);
        ws.room = null;
      }
      const p = room.addPlayer(ws, msg.name, msg.team);
      ws.sendJson({
        t: 'joined',
        youId: p.id,
        team: p.team,
        code: room.code,
        hostId: room.hostId,
        preset: room.presetKey,
        cfg: room.cfg,
        phase: room.phase,
        players: room.getRosterPayload()
      });
      return;
    }

    case 'leave': {
      if (ws.room) {
        ws.room.removePlayer(ws.id);
        ws.room = null;
      }
      ws.sendJson({ t: 'left' });
      return;
    }

    case 'i': {
      const room = ws.room;
      if (!room) return;
      const p = room.clients.get(ws.id);
      if (!p) return;
      const wx = clamp(Number(msg.wx) || 0, -1, 1);
      const wz = clamp(Number(msg.wz) || 0, -1, 1);
      const mag = Math.hypot(wx, wz);
      p.input.seq = Number(msg.seq) || p.input.seq;
      p.input.wx = mag > 1 ? wx / mag : wx;
      p.input.wz = mag > 1 ? wz / mag : wz;
      p.input.sp = Boolean(msg.sp);
      p.input.jh = Boolean(msg.jh);
      if (Number.isFinite(Number(msg.ay))) p.input.aimYaw = Number(msg.ay);
      if (Array.isArray(msg.ev)) {
        for (let i = 0; i < Math.min(6, msg.ev.length); i++) {
          const ev = String(msg.ev[i]);
          if (p.inputQueue.length < 10) p.inputQueue.push(ev);
        }
      }
      return;
    }

    case 'team': {
      const room = ws.room;
      if (!room) return;
      const p = room.clients.get(ws.id);
      if (!p) return;
      const target = msg.team === 'rust' ? 'rust' : (msg.team === 'arc' ? 'arc' : room.pickAutoTeam());
      if (p.team !== target) {
        p.team = target;
        const sp = room.getSpawnPos(target, 0);
        p.pos = makeVec(sp.x, sp.y, sp.z);
        p.vel = makeVec();
        p.yaw = target === 'rust' ? 0 : Math.PI;
        room.broadcastRoster();
      }
      return;
    }

    case 'preset': {
      const room = ws.room;
      if (!room || room.hostId !== ws.id) return;
      room.setPreset(msg.preset, msg.cfg);
      return;
    }

    case 'start': {
      const room = ws.room;
      if (!room || room.hostId !== ws.id) return;
      room.startMatch();
      return;
    }

    case 'reset': {
      const room = ws.room;
      if (!room) return;
      if (room.hostId === ws.id || room.phase === 'lobby') {
        room.triggerKickoffReset(room.phase !== 'lobby');
      }
      return;
    }
  }
}

// ----------------------------------------------------------------------------
// 6. HTTP + RFC 6455 UPGRADE SERVER
// ----------------------------------------------------------------------------
const GAME_HTML_PATH = path.join(__dirname, 'scrappy_x.html');

const server = http.createServer((req, res) => {
  const urlPath = (req.url || '/').split('?')[0];

  if (urlPath === '/health') {
    let playerTotal = 0;
    for (const r of rooms.values()) playerTotal += r.playerCount();
    res.writeHead(200, { 'Content-Type': 'application/json', 'Access-Control-Allow-Origin': '*' });
    res.end(JSON.stringify({ ok: true, rooms: rooms.size, players: playerTotal, uptimeSec: Math.round(process.uptime()) }));
    return;
  }

  if (urlPath === '/' || urlPath === '/index.html' || urlPath === '/scrappy_x.html') {
    if (fs.existsSync(GAME_HTML_PATH)) {
      fs.readFile(GAME_HTML_PATH, (err, data) => {
        if (err) {
          res.writeHead(500, { 'Content-Type': 'text/plain' });
          res.end('Failed to read scrappy_x.html');
          return;
        }
        res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
        res.end(data);
      });
      return;
    }
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
    res.end(
      '<!doctype html><html><body style="font-family:system-ui;background:#14100d;color:#f4e9dc;padding:32px">' +
      '<h1 style="color:#ff9d2e">SCRAPPY X — Multiplayer Relay Online</h1>' +
      '<p>WebSocket endpoint is ready on this host. Place your patched <code>scrappy_x.html</code> next to <code>scrappy_x_server.js</code> to serve the game directly over Wi-Fi!</p>' +
      `<p>Active rooms: <b>${rooms.size}</b> · Health check: <a style="color:#18d8ff" href="/health">/health</a></p>` +
      '</body></html>'
    );
    return;
  }

  res.writeHead(404, { 'Content-Type': 'text/plain' });
  res.end('Not Found');
});

const allClients = new Set();

server.on('upgrade', (req, socket) => {
  const upgrade = (req.headers.upgrade || '').toLowerCase();
  const key = req.headers['sec-websocket-key'];
  if (upgrade !== 'websocket' || !key) {
    socket.destroy();
    return;
  }

  const accept = crypto
    .createHash('sha1')
    .update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11', 'binary')
    .digest('base64');

  socket.write(
    'HTTP/1.1 101 Switching Protocols\r\n' +
    'Upgrade: websocket\r\n' +
    'Connection: Upgrade\r\n' +
    `Sec-WebSocket-Accept: ${accept}\r\n` +
    '\r\n'
  );

  const client = new WsClient(socket, nextClientId++);
  allClients.add(client);

  client.onMessage((msg) => handleClientMessage(client, msg));
  client.onClose(() => {
    allClients.delete(client);
    if (client.room) {
      client.room.removePlayer(client.id);
      client.room = null;
    }
  });
});

// ----------------------------------------------------------------------------
// 7. FIXED-TIMESTEP 60HZ SIMULATION & HOUSEKEEPING LOOPS
// ----------------------------------------------------------------------------
let lastTickMs = Date.now();
let accumSec = 0;

setInterval(() => {
  const now = Date.now();
  const elapsed = Math.min(0.1, (now - lastTickMs) / 1000);
  lastTickMs = now;
  accumSec += elapsed;

  let steps = 0;
  while (accumSec >= TICK_DT && steps < 4) {
    accumSec -= TICK_DT;
    steps++;
    for (const room of rooms.values()) {
      try {
        if (room.playerCount() > 0) room.step(TICK_DT);
      } catch (err) {
        console.error(`[Room ${room.code}] Tick error:`, err && err.message ? err.message : err);
      }
    }
  }
}, 10);

setInterval(() => {
  const now = Date.now();
  for (const c of allClients) {
    if (now - c.lastSeen > STALE_CLIENT_MS) {
      c.close(1001, 'Idle timeout');
    } else {
      c.ping();
    }
  }
  for (const [code, room] of rooms) {
    if (room.playerCount() === 0 && room.emptySince > 0 && now - room.emptySince > ROOM_IDLE_TTL_MS) {
      rooms.delete(code);
    }
  }
}, PING_INTERVAL_MS);

// Print friendly local Mac + iPad LAN addresses
function getLanAddresses() {
  const nets = os.networkInterfaces();
  const out = [];
  for (const name of Object.keys(nets)) {
    for (const ni of nets[name] || []) {
      if (ni.family === 'IPv4' && !ni.internal) out.push(ni.address);
    }
  }
  return out;
}

server.listen(PORT, HOST, () => {
  console.log('==============================================================');
  console.log('  SCRAPPY X — Authoritative Multiplayer Server (Path B)');
  console.log('==============================================================');
  console.log(`  Local Mac :  http://localhost:${PORT}`);
  const lans = getLanAddresses();
  if (lans.length > 0) {
    console.log(`  iPad Wi-Fi:  http://${lans[0]}:${PORT}  (WS: ws://${lans[0]}:${PORT})`);
  }
  console.log(`  Health    :  http://localhost:${PORT}/health`);
  console.log(`  Game HTML :  ${fs.existsSync(GAME_HTML_PATH) ? 'FOUND — serving scrappy_x.html!' : 'Drop scrappy_x.html beside this file to auto-serve'}`);
  console.log('==============================================================');
});