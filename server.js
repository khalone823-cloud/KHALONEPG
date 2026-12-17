'use strict';
// =====================================================
//  픽셀 렐름 온라인 v3 - 도트 멀티플레이 RPG 서버
//  (Render 배포용: node server.js, PORT 환경변수 사용)
// =====================================================
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const SECRET = process.env.SAVE_SECRET || 'pixel-realm-secret-please-change';
const SEED = (Number(process.env.WORLD_SEED) || 777) | 0;
const TS = 16, W = 512, H = 384, CX = 256, CY = 192, TOWN_R = 11;
const RC = 32, RW = W / RC, RH = H / RC, TOWN_RID = RW * RH;
const SPEED = 92, MAXLV = 35;

/* ---------------- 정적 파일 ---------------- */
const PUB = path.join(__dirname, 'public');
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.ico': 'image/x-icon' };
const server = http.createServer((req, res) => {
  let u = decodeURIComponent((req.url || '/').split('?')[0]);
  if (u === '/') u = '/index.html';
  if (u === '/health') { res.writeHead(200); return res.end('ok'); }
  const f = path.join(PUB, path.normalize(u));
  if (!f.startsWith(PUB)) { res.writeHead(403); return res.end(); }
  fs.readFile(f, (e, d) => {
    if (e) { res.writeHead(404); return res.end('not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(f)] || 'application/octet-stream' });
    res.end(d);
  });
});

/* ---------------- 노이즈 / 난수 ---------------- */
function h2(x, y, s) { let h = (Math.imul(x | 0, 374761393) + Math.imul(y | 0, 668265263) + Math.imul(s | 0, 982451653)) | 0; h = Math.imul(h ^ (h >>> 13), 1274126177); h ^= h >>> 16; return (h >>> 0) / 4294967296; }
function vn(x, y, s) { const xi = Math.floor(x), yi = Math.floor(y), xf = x - xi, yf = y - yi, u = xf * xf * (3 - 2 * xf), v = yf * yf * (3 - 2 * yf); const a = h2(xi, yi, s), b = h2(xi + 1, yi, s), c = h2(xi, yi + 1, s), d = h2(xi + 1, yi + 1, s); return a + (b - a) * u + (c - a) * v + (a - b - c + d) * u * v; }
function fbm(x, y, s) { let t = 0, a = .5, f = 1, n = 0; for (let i = 0; i < 4; i++) { t += vn(x * f, y * f, s + i * 131) * a; n += a; a *= .5; f *= 2; } return t / n; }
function mkrng(seed) { let a = seed | 0; return () => { a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const R = mkrng(SEED * 7 + 3);
const rpick = a => a[Math.floor(R() * a.length)];
const rnd = (a, b) => a + Math.random() * (b - a);
const ri = (a, b) => Math.floor(rnd(a, b + 1));
const pick = a => a[Math.floor(Math.random() * a.length)];

/* ---------------- 타일 / 바이옴 ---------------- */
const WATER = 0, GRASS = 1, FOREST = 2, SAND = 3, SNOW = 4, SWAMP = 5, ASH = 6, LAVA = 7, STONE = 8, MOUNT = 9, ROAD = 10, BRIDGE = 11,
  BLOSSOM = 12, JUNGLE = 13, MYCEL = 14, CRYSTG = 15, GRAVE = 16, VOIDG = 17, ABYSS = 18, FAKE = 19, HOUSE = 20;
const MEADOW = 0, FORESTB = 1, DESERT = 2, SNOWB = 3, SWAMPB = 4, VOLC = 5, TOWN = 6, CHERRY = 7, JUNGLEB = 8, MUSH = 9, CRYST = 10, GRAVEB = 11, VOIDB = 12;
const NB = 13;
const BLOCK = new Set([WATER, LAVA, MOUNT, ABYSS, HOUSE]);
const GROUND = [GRASS, FOREST, SAND, SNOW, SWAMP, ASH, GRASS, BLOSSOM, JUNGLE, MYCEL, CRYSTG, GRAVE, VOIDG];
const LOWT = [WATER, WATER, WATER, WATER, WATER, LAVA, WATER, WATER, WATER, WATER, WATER, WATER, ABYSS];
const BBASE = [1, 3, 6, 9, 9, 15, 0, 4, 8, 7, 12, 11, 18];
const BIOME_NAME = ['초원', '숲', '사막', '설원', '늪지', '화산 (무법지대)', '마을', '벚꽃 계곡', '정글', '버섯 숲', '수정 고원', '해골 황무지', '공허 (무법지대)'];
const FORCED_PVP = new Set([VOLC, VOIDB]);

const tiles = new Uint8Array(W * H), biome = new Uint8Array(W * H);
// 바이옴 씨앗 (보로노이)
const seeds = [];
{
  const GX = 14, GY = 10;
  for (let j = 0; j < GY; j++) for (let i = 0; i < GX; i++) {
    const x = (i + .5 + (R() - .5) * .8) * W / GX, y = (j + .5 + (R() - .5) * .8) * H / GY;
    const d = Math.hypot((x - CX) / CX, (y - CY) / CY);
    let b;
    if (d < .25) b = MEADOW;
    else if (d < .42) b = rpick([MEADOW, CHERRY, FORESTB, MEADOW, CHERRY]);
    else if (d < .64) b = rpick([FORESTB, DESERT, SWAMPB, CHERRY, MUSH, JUNGLEB, SNOWB]);
    else if (d < .85) b = rpick([SNOWB, DESERT, JUNGLEB, MUSH, GRAVEB, CRYST, SWAMPB, GRAVEB]);
    else b = rpick([VOLC, CRYST, GRAVEB, VOIDB, SNOWB, VOLC]);
    seeds.push({ x, y, b, d });
  }
  // 화산과 공허는 반드시 존재 (가장 먼 씨앗 중에서)
  const far = seeds.slice().sort((a, b) => b.d - a.d);
  if (!seeds.some(s => s.b === VOIDB)) far[0].b = VOIDB;
  if (!seeds.some(s => s.b === VOLC)) { const s = far.find(s => s.b !== VOIDB); s.b = VOLC; }
  // 모든 바이옴이 최소 1번은 등장
  for (const b of [FORESTB, DESERT, SWAMPB, SNOWB, CHERRY, JUNGLEB, MUSH, CRYST, GRAVEB]) if (!seeds.some(s => s.b === b)) { const s = seeds.filter(s => s.d > .45 && s.d < .85 && seeds.filter(t => t.b === s.b).length > 1); if (s.length) rpick(s).b = b; }
}
for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
  const i = y * W + x, td = Math.hypot(x - CX, y - CY);
  const wx = x + (fbm(x / 28, y / 28, SEED + 5) - .5) * 52, wy = y + (fbm(x / 28, y / 28, SEED + 9) - .5) * 52;
  let best = 1e9, b = MEADOW;
  for (let k = 0; k < seeds.length; k++) { const s = seeds[k], d = (wx - s.x) * (wx - s.x) + (wy - s.y) * (wy - s.y); if (d < best) { best = d; b = s.b; } }
  if (td < TOWN_R) b = TOWN;
  let t = GROUND[b];
  if (b === TOWN) t = td < 7.5 ? STONE : GRASS;
  else {
    const e = fbm(x / 13, y / 13, SEED + 1);
    if (e < (b === VOIDB ? .36 : .33)) t = LOWT[b];
    else if (e > .68) t = MOUNT;
    else if (b === SWAMPB && fbm(x / 4, y / 4, SEED + 11) > .62) t = WATER;
    else if (b === JUNGLEB && fbm(x / 6, y / 6, SEED + 12) > .66) t = WATER;
  }
  if (x < 2 || y < 2 || x >= W - 2 || y >= H - 2) t = WATER;
  tiles[i] = t; biome[i] = b;
}
// 도로 + 다리
function road(x, y) { const i = y * W + x; if (biome[i] === TOWN) { tiles[i] = STONE; return; } tiles[i] = (tiles[i] === WATER || tiles[i] === LAVA || tiles[i] === ABYSS) ? BRIDGE : ROAD; }
for (let x = 3; x < W - 3; x++) { road(x, CY - 1); road(x, CY); }
for (let y = 3; y < H - 3; y++) { road(CX - 1, y); road(CX, y); }

const tileAt = (px, py) => { const tx = px / TS | 0, ty = py / TS | 0; if (tx < 0 || ty < 0 || tx >= W || ty >= H) return WATER; return tiles[ty * W + tx]; };
const biomeAt = (px, py) => { const tx = Math.max(0, Math.min(W - 1, px / TS | 0)), ty = Math.max(0, Math.min(H - 1, py / TS | 0)); return biome[ty * W + tx]; };
const walk = (px, py) => !BLOCK.has(tileAt(px, py));
const safeAt = (px, py) => { const tx = px / TS | 0, ty = py / TS | 0; if (tx < 0 || ty < 0 || tx >= W || ty >= H) return -1; return safe[ty * W + tx]; };
const inTown = (px, py) => safeAt(px, py) >= 0;
const normDist = (px, py) => Math.hypot((px / TS - CX) / CX, (py / TS - CY) / CY);
const tWalk = (x, y) => x > 2 && y > 2 && x < W - 3 && y < H - 3 && !BLOCK.has(tiles[y * W + x]);

/* ---------------- 비밀 정원 (가짜 벽 뒤) ---------------- */
const gladeSet = new Set(), glades = [];
{
  const cands = [];
  for (let k = 0; k < 12000 && cands.length < 1200; k++) {
    const x = 12 + Math.floor(R() * (W - 24)), y = 12 + Math.floor(R() * (H - 24)), b = biome[y * W + x], d = Math.hypot((x - CX) / CX, (y - CY) / CY);
    if (![FORESTB, JUNGLEB, MUSH, CHERRY, SNOWB, GRAVEB].includes(b) || d < .35 || d > .85) continue;
    if (Math.abs(x - CX) < 10 || Math.abs(y - CY) < 10) continue;
    cands.push({ x, y, b });
  }
  const want = [FORESTB, MUSH, JUNGLEB, CHERRY, GRAVEB, SNOWB, FORESTB, MUSH];
  for (const wb of want) {
    if (glades.length >= 5) break;
    const c = cands.find(c => c.b === wb && glades.every(g => Math.hypot(g.x - c.x, g.y - c.y) > 70));
    if (!c) continue;
    const g = { x: c.x, y: c.y, b: c.b, id: glades.length };
    for (let dy = -8; dy <= 8; dy++) for (let dx = -8; dx <= 8; dx++) {
      const r = Math.hypot(dx, dy), i = (c.y + dy) * W + c.x + dx;
      if (r <= 4.3) { tiles[i] = GROUND[c.b]; biome[i] = c.b; gladeSet.add(i); }
      else if (r <= 7.2) { tiles[i] = MOUNT; biome[i] = c.b; }
    }
    const a = Math.floor(R() * 4) * Math.PI / 2, ca = Math.round(Math.cos(a)), sa = Math.round(Math.sin(a));
    for (let r = 4; r <= 8; r++) { const i = (c.y + sa * r) * W + c.x + ca * r; tiles[i] = r <= 7 ? FAKE : GROUND[c.b]; }
    for (let r = 8; r <= 10; r++) { const i = (c.y + sa * r) * W + c.x + ca * r; if (BLOCK.has(tiles[i])) tiles[i] = GROUND[c.b]; }
    glades.push(g);
  }
}

/* ---------------- 작은 마을들 ---------------- */
const VNAMES = ['버드나무골', '여우목 마을', '은빛샘 마을', '바람개비 마을', '황금보리 마을', '푸른안개 마을', '돌다리 마을', '달맞이 마을', '별빛언덕 마을', '소금바위 마을', '붉은지붕 마을', '이슬 마을', '늑대고개 마을', '서리마루 마을', '모래시계 마을', '등불 마을', '참나무 마을', '까마귀둥지 마을', '뿌리 마을', '종소리 마을'];
const safe = new Int16Array(W * H).fill(-1), noSpawn = new Uint8Array(W * H);
const villages = [], houses = [], stations = [];
for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (Math.hypot(x - CX, y - CY) < TOWN_R) safe[y * W + x] = TOWN_RID;
{
  for (let k = 0; k < 40000 && villages.length < 18; k++) {
    const x = 16 + Math.floor(R() * (W - 32)), y = 16 + Math.floor(R() * (H - 32)), i = y * W + x, b = biome[i], d = Math.hypot((x - CX) / CX, (y - CY) / CY);
    if (d < .2 || d > .93 || b === VOLC || b === VOIDB || b === TOWN) continue;
    if (Math.abs(x - CX) < 6 || Math.abs(y - CY) < 6) continue;
    if (villages.some(v => Math.hypot(v.x - x, v.y - y) < 62) || glades.some(g => Math.hypot(g.x - x, g.y - y) < 24)) continue;
    let land = 0, tot = 0; for (let dy = -8; dy <= 8; dy++) for (let dx = -8; dx <= 8; dx++) if (dx * dx + dy * dy <= 64) { tot++; if (!BLOCK.has(tiles[(y + dy) * W + x + dx])) land++; }
    if (land / tot < .62) continue;
    const id = villages.length; villages.push({ id, x, y, b, n: VNAMES[id % VNAMES.length], r: 9, rid: TOWN_RID + 1 + id });
  }
  for (const v of villages) {
    const g = v.b === VOLC || v.b === VOIDB ? GRASS : GROUND[v.b];
    for (let dy = -9; dy <= 9; dy++) for (let dx = -9; dx <= 9; dx++) {
      const r = Math.hypot(dx, dy), i = (v.y + dy) * W + v.x + dx; if (r > 9.2 || gladeSet.has(i)) continue;
      if (r <= 3.3) tiles[i] = STONE; else if (r <= 8.6 || BLOCK.has(tiles[i])) tiles[i] = g;
      safe[i] = v.rid;
    }
    const spots = [[-7, -6], [3, -6], [-7, 3], [4, 3], [-2, -8]].filter(() => R() < .8).slice(0, 4);
    if (spots.length < 2) spots.push([-7, -6], [4, 3]);
    for (const [ox, oy] of spots) {
      const hx = v.x + ox, hy = v.y + oy; let ok = true;
      for (let a = 0; a < 3; a++) for (let b = 0; b < 2; b++) if (tiles[(hy + b) * W + hx + a] === HOUSE) ok = false;
      if (!ok) continue;
      for (let a = 0; a < 3; a++) for (let b = 0; b < 2; b++) tiles[(hy + b) * W + hx + a] = HOUSE;
      houses.push({ x: hx, y: hy, w: 3, h: 2, s: Math.floor(R() * 4), b: v.b });
    }
    const P = (dx, dy) => ({ x: (v.x + dx) * TS + 8, y: (v.y + dy) * TS + 10 });
    stations.push({ k: 'well', n: '마을 우물', ...P(0, 0), v: v.id });
    stations.push({ k: 'board', n: '마을 게시판', ...P(-3, -2), v: v.id });
    stations.push({ k: 'shop', n: '마을 상인', ...P(3, -1), v: v.id });
    stations.push({ k: 'waystone', n: '순간이동 비석', ...P(0, 4), v: v.id });
    if (R() < .5) stations.push({ k: 'forge', n: '마을 대장간', ...P(-3, 2), v: v.id });
  }
  // 마을을 길로 잇기 (가장 가까운 이전 마을 또는 중앙 마을)
  const roadTo = (x0, y0, x1, y1) => {
    const put = (x, y) => { const i = y * W + x; if (x < 3 || y < 3 || x >= W - 3 || y >= H - 3) return; if (safe[i] >= 0 || tiles[i] === HOUSE) return; if (glades.some(g => Math.hypot(g.x - x, g.y - y) < 10)) return; tiles[i] = (tiles[i] === WATER || tiles[i] === LAVA || tiles[i] === ABYSS) ? BRIDGE : (tiles[i] === BRIDGE ? BRIDGE : 10); };
    const sx = Math.sign(x1 - x0); for (let x = x0; x !== x1; x += sx) { put(x, y0); put(x, y0 + 1); }
    const sy = Math.sign(y1 - y0); for (let y = y0; y !== y1 + sy && sy; y += sy) { put(x1, y); put(x1 + 1, y); }
  };
  const nodesV = [{ x: CX, y: CY }];
  for (const v of villages) { let best = nodesV[0], bd = 1e9; for (const o of nodesV) { const d = Math.hypot(o.x - v.x, o.y - v.y); if (d < bd) { bd = d; best = o; } } roadTo(v.x, v.y, best.x, best.y); nodesV.push(v); }
  for (let i = 0; i < W * H; i++) if (safe[i] >= 0) { const x = i % W, y = i / W | 0; for (let dy = -5; dy <= 5; dy++) for (let dx = -5; dx <= 5; dx++) { const xx = x + dx, yy = y + dy; if (xx >= 0 && yy >= 0 && xx < W && yy < H) noSpawn[yy * W + xx] = 1; } }
}

/* ---------------- 지역 이름 ---------------- */
const RN = {
  0: [['햇살', '바람', '민들레', '양치기', '황금', '고요한', '나비', '푸른', '들꽃', '종달새', '토끼', '클로버'], ['들판', '언덕', '평원', '초원', '들녘', '목초지']],
  1: [['속삭이는', '이끼 낀', '늑대', '고목', '그늘진', '사냥꾼의', '안개', '뿌리 깊은', '부엉이', '참나무'], ['숲', '숲길', '수풀', '골짜기', '삼림']],
  2: [['붉은', '전갈', '잊힌', '태양의', '바람 깎인', '유리', '해골', '신기루', '모래폭풍', '구리'], ['사막', '모래언덕', '협곡', '오아시스', '황야', '분지']],
  3: [['서리', '얼음', '눈보라', '백색', '침묵의', '빙하', '겨울', '늑대별', '얼어붙은', '오로라'], ['고원', '설원', '능선', '호수', '계곡', '빙원']],
  4: [['썩은', '안개', '망자의', '독버섯', '검은', '개구리', '가라앉은', '거머리', '잿빛', '이끼'], ['늪', '습지', '수렁', '늪지', '갈대밭', '웅덩이']],
  5: [['용암', '잿빛', '불꽃', '화염', '흑요석', '용의', '유황', '타오르는'], ['균열', '황야', '심장부', '제단', '평원', '둥지', '분지', '협곡']],
  7: [['벚꽃', '꽃잎', '봄바람', '분홍', '여우', '달빛', '연분홍', '꿈결'], ['계곡', '언덕', '정원', '오솔길', '동산', '들']],
  8: [['초록', '덩굴', '독개구리', '사마귀', '우거진', '앵무새', '폭포', '원시'], ['정글', '밀림', '수풀', '계곡', '늪숲', '협곡']],
  9: [['포자', '버섯', '보랏빛', '반딧불', '기묘한', '몽환의', '곰팡이', '균사'], ['숲', '군락', '동굴숲', '골짜기', '정원', '언덕']],
  10: [['수정', '프리즘', '무지개', '빛나는', '유리', '청금석', '반짝이는', '결정'], ['고원', '협곡', '동굴', '평원', '첨탑', '계곡']],
  11: [['해골', '묘지', '망령', '잊힌', '뼈', '저주받은', '달 없는', '부서진'], ['무덤', '황무지', '묘역', '언덕', '평원', '성채']],
  12: [['공허', '심연', '별 없는', '뒤틀린', '허무의', '어둠의', '잊혀진', '무한'], ['균열', '틈새', '평원', '심연', '경계', '제단']],
};
const regions = [];
{
  const pools = {};
  for (const b in RN) { const [a, c] = RN[b], all = []; for (const p of a) for (const q of c) all.push(p + ' ' + q); for (let i = all.length - 1; i > 0; i--) { const j = Math.floor(R() * (i + 1));[all[i], all[j]] = [all[j], all[i]]; } pools[b] = all; }
  for (let cy = 0; cy < RH; cy++) for (let cx = 0; cx < RW; cx++) {
    const cnt = new Array(NB).fill(0);
    for (let y = cy * RC; y < cy * RC + RC; y++) for (let x = cx * RC; x < cx * RC + RC; x++) { const i = y * W + x; if (tiles[i] !== WATER) cnt[biome[i]]++; }
    cnt[TOWN] = 0; let b = 0; for (let k = 1; k < NB; k++) if (cnt[k] > cnt[b]) b = k;
    const n = pools[b].shift() || ('이름 없는 ' + BIOME_NAME[b] + ' ' + (regions.length + 1));
    regions.push({ id: regions.length, n, b });
  }
  regions.push({ id: TOWN_RID, n: '시작의 마을 아르덴', b: TOWN });
  for (const v of villages) regions.push({ id: v.rid, n: v.n, b: TOWN, v: v.id });
}
function regionAt(px, py) { const tx = px / TS, ty = py / TS; const sf = safeAt(px, py); if (sf >= 0) return sf; return Math.min(RH - 1, Math.max(0, ty / RC | 0)) * RW + Math.min(RW - 1, Math.max(0, tx / RC | 0)); }

/* ---------------- 아이템 ---------------- */
// u:1 = 고유 레어드롭, u:2 = 히든 / fx: 특수 효과
const ITEMS = {
  wood: { n: '나무', t: 'mat', v: 2, c: '#9a6a3a' }, stone: { n: '돌', t: 'mat', v: 2, c: '#9a9aa4' },
  iron: { n: '철광석', t: 'mat', v: 6, c: '#c9a58a' }, gold_ore: { n: '금광석', t: 'mat', v: 15, c: '#ffd24a' },
  herb: { n: '약초', t: 'mat', v: 3, c: '#5ccf55' }, gel: { n: '슬라임 젤', t: 'mat', v: 3, c: '#8ef08e' },
  hide: { n: '늑대 가죽', t: 'mat', v: 5, c: '#b08060' }, stinger: { n: '전갈 독침', t: 'mat', v: 8, c: '#d07a30' },
  crystal: { n: '얼음 수정', t: 'mat', v: 12, c: '#8fe0ff' }, moss: { n: '늪 이끼', t: 'mat', v: 10, c: '#6f8f4a' },
  ember: { n: '불씨 결정', t: 'mat', v: 18, c: '#ff6a2a' }, scale: { n: '용의 비늘', t: 'mat', v: 120, c: '#c0302a' },
  petal: { n: '벚꽃잎', t: 'mat', v: 5, c: '#ffb0d0' }, foxfire: { n: '여우불', t: 'mat', v: 9, c: '#7fd0ff' },
  vine: { n: '정글 덩굴', t: 'mat', v: 6, c: '#4aa04a' }, blade: { n: '사마귀 날', t: 'mat', v: 11, c: '#a8e05a' },
  spore: { n: '빛나는 포자', t: 'mat', v: 8, c: '#c08aff' }, bone: { n: '오래된 뼈', t: 'mat', v: 10, c: '#ece4d0' },
  prism: { n: '프리즘 결정', t: 'mat', v: 22, c: '#e08aff' }, voidshard: { n: '공허 파편', t: 'mat', v: 35, c: '#8a5aff' },
  abyssgem: { n: '심연의 보석', t: 'mat', v: 300, c: '#5a2aff' }, gjelly: { n: '황금 젤리', t: 'mat', v: 500, c: '#ffd24a' },
  potion: { n: '회복 물약', t: 'use', heal: 60, v: 8, c: '#ff4a5a', d: '체력 60 회복' },
  hipotion: { n: '상급 회복 물약', t: 'use', heal: 180, v: 25, c: '#d84aff', d: '체력 180 회복' },
  elixir: { n: '불사조 엘릭서', t: 'use', heal: 99999, v: 70, c: '#ffb02a', d: '체력 완전 회복' },
  tmap: { n: '낡은 보물 지도', t: 'use', map: 1, v: 40, c: '#d8b878', d: '사용하면 숨겨진 매장 보물의 위치가 지도에 표시된다' },
  wsword: { n: '나무 검', t: 'weapon', atk: 4, v: 5, lv: 1, c: '#b0804a' },
  ssword: { n: '돌 검', t: 'weapon', atk: 8, v: 12, lv: 3, c: '#a8a8b0' },
  isword: { n: '철 검', t: 'weapon', atk: 14, v: 35, lv: 6, c: '#dfe4ea' },
  bsword: { n: '벚꽃 검', t: 'weapon', atk: 17, v: 60, lv: 7, c: '#ffb0d0' },
  gsword: { n: '황금 장검', t: 'weapon', atk: 19, v: 80, lv: 9, c: '#ffd24a' },
  csword: { n: '수정 검', t: 'weapon', atk: 25, v: 120, lv: 12, c: '#8fe0ff' },
  psword: { n: '프리즘 검', t: 'weapon', atk: 30, v: 200, lv: 13, c: '#e08aff' },
  esword: { n: '화염 대검', t: 'weapon', atk: 36, v: 260, lv: 16, c: '#ff6a2a' },
  dsword: { n: '용살검', t: 'weapon', atk: 50, v: 900, lv: 20, c: '#ff3040' },
  vsword: { n: '공허검', t: 'weapon', atk: 62, v: 1500, lv: 25, c: '#8a5aff' },
  wbow: { n: '나무 활', t: 'weapon', bow: 1, atk: 4, v: 6, lv: 1, c: '#b0804a' },
  hbow: { n: '사냥꾼의 활', t: 'weapon', bow: 1, atk: 11, v: 40, lv: 5, c: '#7a5a3a' },
  jbow: { n: '정글 덩굴활', t: 'weapon', bow: 1, atk: 17, v: 70, lv: 8, c: '#4aa04a' },
  cbow: { n: '수정 활', t: 'weapon', bow: 1, atk: 22, v: 130, lv: 12, c: '#8fe0ff' },
  ebow: { n: '화염 장궁', t: 'weapon', bow: 1, atk: 31, v: 260, lv: 16, c: '#ff6a2a' },
  vbow: { n: '공허 장궁', t: 'weapon', bow: 1, atk: 55, v: 1500, lv: 25, c: '#8a5aff' },
  larmor: { n: '가죽 갑옷', t: 'armor', def: 3, v: 14, lv: 2, c: '#9a6a44' },
  sarmor: { n: '포자 갑옷', t: 'armor', def: 6, hp: 20, v: 40, lv: 6, c: '#a07ad0' },
  iarmor: { n: '철 갑옷', t: 'armor', def: 8, v: 50, lv: 7, c: '#b8bec8' },
  marmor: { n: '늪지 망토 갑옷', t: 'armor', def: 10, hp: 30, v: 90, lv: 10, c: '#5f7f44' },
  barmor: { n: '뼈 갑옷', t: 'armor', def: 14, hp: 20, v: 130, lv: 11, c: '#ddd4bc' },
  carmor: { n: '수정 갑옷', t: 'armor', def: 16, v: 150, lv: 13, c: '#7fd0f0' },
  earmor: { n: '화염 갑옷', t: 'armor', def: 20, v: 300, lv: 16, c: '#e0502a' },
  darmor: { n: '용린 갑옷', t: 'armor', def: 28, hp: 60, v: 1000, lv: 20, c: '#9a1c24' },
  varmor: { n: '공허 갑주', t: 'armor', def: 36, hp: 100, v: 1600, lv: 25, c: '#5a3aa0' },
  charm: { n: '생명의 부적', t: 'acc', hp: 40, v: 30, lv: 3, c: '#5ccf55' },
  ring: { n: '독침 반지', t: 'acc', atk: 6, v: 60, lv: 7, c: '#d07a30' },
  goldring: { n: '황금 반지', t: 'acc', atk: 4, def: 4, hp: 30, v: 120, lv: 9, c: '#ffd24a' },
  frost: { n: '서리 목걸이', t: 'acc', def: 6, hp: 60, v: 160, lv: 12, c: '#8fe0ff' },
  prismr: { n: '프리즘 반지', t: 'acc', atk: 8, def: 8, hp: 40, v: 220, lv: 13, c: '#e08aff' },
  heart: { n: '불꽃 심장', t: 'acc', atk: 12, hp: 50, v: 280, lv: 16, c: '#ff6a2a' },
  dragoneye: { n: '용의 눈', t: 'acc', atk: 18, def: 8, hp: 100, v: 1000, lv: 20, c: '#ff3040' },
  // ---- 몬스터 고유 레어드롭 ----
  uq_slime: { n: '왕슬라임의 왕관', t: 'acc', u: 1, hp: 60, def: 4, fx: { regen: 1 }, v: 600, lv: 3, c: '#62d45a' },
  uq_wolf: { n: '달빛 송곳니', t: 'weapon', u: 1, atk: 16, fx: { ls: .08 }, v: 900, lv: 5, c: '#dfe8ff' },
  uq_fox: { n: '구미호의 방울', t: 'acc', u: 1, atk: 8, hp: 40, fx: { spd: .15 }, v: 1200, lv: 6, c: '#7fd0ff' },
  uq_scorp: { n: '맹독 꼬리검', t: 'weapon', u: 1, atk: 24, fx: { crit: .12 }, v: 1500, lv: 8, c: '#9aff4a' },
  uq_shroom: { n: '포자 군주의 망토', t: 'armor', u: 1, def: 14, hp: 40, fx: { dodge: .12 }, v: 1600, lv: 9, c: '#c08aff' },
  uq_mantis: { n: '사마귀 쌍낫', t: 'weapon', u: 1, atk: 30, fx: { crit: .2 }, v: 2000, lv: 10, c: '#a8e05a' },
  uq_spirit: { n: '서리 정령의 활', t: 'weapon', bow: 1, u: 1, atk: 30, fx: { pierce: 1 }, v: 2200, lv: 11, c: '#bff0ff' },
  uq_zombie: { n: '망자의 심장', t: 'acc', u: 1, hp: 140, fx: { thorns: .25 }, v: 2200, lv: 11, c: '#8a3a5a' },
  uq_skel: { n: '해골왕의 장궁', t: 'weapon', bow: 1, u: 1, atk: 36, fx: { multi: 1 }, v: 3000, lv: 13, c: '#ece4d0' },
  uq_golem: { n: '프리즘 심장 갑옷', t: 'armor', u: 1, def: 26, hp: 90, fx: { thorns: .12 }, v: 3200, lv: 14, c: '#e08aff' },
  uq_imp: { n: '임프 군주의 뿔', t: 'acc', u: 1, atk: 22, fx: { crit: .1, gold: .3 }, v: 3800, lv: 16, c: '#ff5a3a' },
  uq_void: { n: '공허의 눈동자', t: 'acc', u: 1, atk: 26, def: 10, hp: 100, fx: { ls: .06 }, v: 6000, lv: 20, c: '#a86aff' },
  uq_dragon: { n: '태고의 용심검', t: 'weapon', u: 1, atk: 75, fx: { ls: .1, crit: .1 }, v: 12000, lv: 22, c: '#ff4a2a' },
  uq_vlord: { n: '심연 군주의 갑주', t: 'armor', u: 1, def: 44, hp: 220, fx: { dodge: .1, thorns: .2 }, v: 15000, lv: 28, c: '#7a3aff' },
  uq_gslime: { n: '행운의 황금 반지', t: 'acc', u: 1, hp: 40, fx: { gold: .5, xp: .15 }, v: 5000, lv: 1, c: '#ffe066' },
  // ---- 히든 (비밀로만 얻는 장비) ----
  hd_fairy: { n: '요정왕의 반지', t: 'acc', u: 2, atk: 12, def: 10, hp: 80, fx: { regen: 1 }, v: 4000, lv: 8, c: '#a8ffd8' },
  hd_bow: { n: '숨은 숲의 장궁', t: 'weapon', bow: 1, u: 2, atk: 40, fx: { multi: 1, pierce: 1 }, v: 6000, lv: 12, c: '#6affa0' },
  hd_cloak: { n: '망각의 망토', t: 'armor', u: 2, def: 22, fx: { dodge: .18, spd: .1 }, v: 6000, lv: 12, c: '#6a7aa0' },
  hd_seal: { n: '고대인의 인장', t: 'acc', u: 2, atk: 24, def: 14, hp: 160, fx: { xp: .3 }, v: 9000, lv: 15, c: '#ffd88a' },
  hd_lantern: { n: '길 잃은 자의 등불', t: 'acc', u: 2, atk: 14, hp: 90, fx: { spd: .12, regen: 1 }, v: 5000, lv: 10, c: '#ffe08a' },
  hd_boots: { n: '바람걸음 장화', t: 'armor', u: 2, def: 18, hp: 60, fx: { spd: .2, dodge: .08 }, v: 5000, lv: 10, c: '#9ad8ff' },
  essence: { n: '희귀의 정수', t: 'mat', v: 800, c: '#ff8aff' },
  ess_blade: { n: '정수의 대검', t: 'weapon', atk: 72, fx: { crit: .1 }, v: 3000, lv: 27, c: '#ff8aff' },
  ess_bow: { n: '정수의 활', t: 'weapon', bow: 1, atk: 64, fx: { pierce: 1 }, v: 3000, lv: 27, c: '#ff8aff' },
  ess_mail: { n: '정수 갑옷', t: 'armor', def: 42, hp: 160, v: 3000, lv: 27, c: '#d070ff' },
  ess_charm: { n: '정수 부적', t: 'acc', atk: 20, def: 12, hp: 120, v: 2500, lv: 24, c: '#ff8aff' },
  // ---- 신화 (아주아주 낮은 확률) ----
  my_star: { n: '별을 삼킨 검', t: 'weapon', u: 3, atk: 110, fx: { ls: .12, crit: .25 }, v: 80000, lv: 20, c: '#fff6a0' },
  my_bow: { n: '여명의 장궁', t: 'weapon', bow: 1, u: 3, atk: 100, fx: { multi: 1, pierce: 1, crit: .15 }, v: 80000, lv: 20, c: '#ffd0a0' },
  my_armor: { n: '세계수의 갑주', t: 'armor', u: 3, def: 60, hp: 400, fx: { regen: 1, thorns: .2 }, v: 80000, lv: 20, c: '#a0ffb0' },
  my_ring: { n: '시간의 반지', t: 'acc', u: 3, atk: 30, def: 20, hp: 150, fx: { spd: .25, dodge: .15 }, v: 70000, lv: 15, c: '#a0e8ff' },
  my_crown: { n: '신들의 왕관', t: 'acc', u: 3, atk: 40, def: 25, hp: 250, fx: { xp: .5, gold: .5 }, v: 100000, lv: 25, c: '#ffe066' },
  my_egg: { n: '황금 드래곤 알', t: 'mat', u: 3, v: 50000, c: '#ffd24a' },
  my_clover: { n: '네잎 클로버', t: 'acc', u: 3, hp: 30, fx: { luck: 1 }, v: 8000, lv: 1, c: '#6aff6a' },
  hd_pirate: { n: '해적왕의 금화 주머니', t: 'acc', u: 2, hp: 50, fx: { gold: .6 }, v: 3000, lv: 5, c: '#e0b040' },
};
const RECIPES = [
  { o: 'wsword', need: { wood: 5 } }, { o: 'wbow', need: { wood: 6, gel: 2 } },
  { o: 'potion', k: 2, need: { herb: 2, gel: 1 } }, { o: 'ssword', need: { wood: 3, stone: 6 } },
  { o: 'larmor', need: { hide: 6 } }, { o: 'charm', need: { herb: 4, gel: 3, hide: 2 } },
  { o: 'hbow', need: { wood: 8, hide: 4, iron: 2 } }, { o: 'sarmor', need: { spore: 10, hide: 6 } },
  { o: 'isword', need: { wood: 4, iron: 6 } }, { o: 'iarmor', need: { iron: 10, hide: 4 } },
  { o: 'bsword', need: { petal: 8, foxfire: 4, iron: 4 } }, { o: 'jbow', need: { vine: 8, blade: 3, wood: 8 } },
  { o: 'ring', need: { stinger: 5, iron: 3 } }, { o: 'goldring', need: { gold_ore: 5, stinger: 3 } },
  { o: 'gsword', need: { gold_ore: 6, iron: 6 } }, { o: 'hipotion', k: 2, need: { herb: 4, crystal: 1, moss: 1 } },
  { o: 'marmor', need: { moss: 8, iron: 6, hide: 4 } }, { o: 'barmor', need: { bone: 12, iron: 8 } },
  { o: 'csword', need: { crystal: 8, iron: 6 } }, { o: 'cbow', need: { crystal: 6, wood: 10, hide: 4 } },
  { o: 'carmor', need: { crystal: 12, iron: 8 } }, { o: 'frost', need: { crystal: 6, gold_ore: 3 } },
  { o: 'psword', need: { prism: 8, crystal: 6, iron: 6 } }, { o: 'prismr', need: { prism: 6, gold_ore: 4 } },
  { o: 'esword', need: { ember: 10, iron: 10, crystal: 4 } }, { o: 'ebow', need: { ember: 8, crystal: 4, wood: 12 } },
  { o: 'earmor', need: { ember: 14, iron: 10 } }, { o: 'heart', need: { ember: 10, gold_ore: 6 } },
  { o: 'elixir', need: { herb: 6, ember: 2, crystal: 2 } },
  { o: 'dsword', need: { scale: 5, ember: 10, gold_ore: 10 } }, { o: 'darmor', need: { scale: 6, ember: 10, crystal: 10 } },
  { o: 'dragoneye', need: { scale: 3, gold_ore: 12, crystal: 8 } },
  { o: 'vsword', need: { voidshard: 12, abyssgem: 2, prism: 6 } }, { o: 'vbow', need: { voidshard: 10, abyssgem: 2, vine: 10 } },
  { o: 'varmor', need: { voidshard: 14, abyssgem: 3, bone: 10 } },
  { o: 'ess_charm', need: { essence: 2, gold_ore: 10, prism: 4 } }, { o: 'ess_blade', need: { essence: 3, voidshard: 8, prism: 6 } },
  { o: 'ess_bow', need: { essence: 3, voidshard: 8, vine: 12 } }, { o: 'ess_mail', need: { essence: 3, bone: 12, voidshard: 8 } },
];
const SHOP = { potion: 20, hipotion: 70, wsword: 12, wbow: 15 };

/* ---------------- 몬스터 ---------------- */
const MON = {
  slime: { n: '슬라임', hp: 32, atk: 6, def: 0, spd: 38, xp: 9, g: [1, 4], drop: 'gel', ag: 90, base: 1, uq: 'uq_slime' , rn: '무지개 슬라임' },
  wolf: { n: '숲 늑대', hp: 55, atk: 9, def: 2, spd: 72, xp: 16, g: [3, 7], drop: 'hide', ag: 140, base: 3, uq: 'uq_wolf' , rn: '은빛 늑대왕' },
  fox: { n: '여우불 정령', hp: 60, atk: 10, def: 2, spd: 84, xp: 19, g: [4, 8], drop: 'foxfire', ag: 150, base: 4, uq: 'uq_fox' , rn: '구미호' },
  scorpion: { n: '모래 전갈', hp: 80, atk: 13, def: 4, spd: 55, xp: 25, g: [5, 10], drop: 'stinger', ag: 120, base: 6, uq: 'uq_scorp' , rn: '황제 전갈' },
  shroom: { n: '포자 괴물', hp: 120, atk: 12, def: 6, spd: 34, xp: 27, g: [5, 11], drop: 'spore', ag: 100, base: 7, uq: 'uq_shroom' , rn: '포자 여왕' },
  mantis: { n: '정글 사마귀', hp: 95, atk: 17, def: 4, spd: 80, xp: 30, g: [6, 12], drop: 'blade', ag: 150, base: 8, uq: 'uq_mantis' , rn: '에메랄드 사마귀' },
  spirit: { n: '얼음 정령', hp: 90, atk: 15, def: 5, spd: 48, xp: 32, g: [6, 12], drop: 'crystal', ag: 150, base: 9, rng: 'ice', uq: 'uq_spirit' , rn: '얼음 여왕' },
  zombie: { n: '늪 망자', hp: 130, atk: 15, def: 7, spd: 42, xp: 34, g: [6, 13], drop: 'moss', ag: 110, base: 9, uq: 'uq_zombie' , rn: '늪의 군주' },
  skeleton: { n: '해골 궁수', hp: 110, atk: 18, def: 6, spd: 50, xp: 40, g: [8, 15], drop: 'bone', ag: 170, base: 11, rng: 'bone', uq: 'uq_skel' , rn: '리치' },
  golem: { n: '수정 골렘', hp: 220, atk: 20, def: 12, spd: 32, xp: 46, g: [9, 17], drop: 'prism', ag: 110, base: 12, uq: 'uq_golem' , rn: '다이아몬드 골렘' },
  imp: { n: '화염 임프', hp: 140, atk: 21, def: 9, spd: 66, xp: 48, g: [10, 20], drop: 'ember', ag: 160, base: 15, rng: 'fire', uq: 'uq_imp' , rn: '불꽃 악마' },
  voideye: { n: '공허의 눈', hp: 170, atk: 26, def: 11, spd: 58, xp: 60, g: [14, 26], drop: 'voidshard', ag: 180, base: 18, rng: 'void', uq: 'uq_void' , rn: '공허의 관찰자' },
  gslime: { n: '황금 슬라임', hp: 420, atk: 0, def: 6, spd: 78, xp: 400, g: [400, 900], drop: 'gjelly', ag: 160, base: 10, flee: 1, uq: 'uq_gslime' },
  dragon: { n: '고대 화염룡', hp: 4500, atk: 40, def: 14, spd: 46, xp: 2500, g: [500, 800], drop: 'scale', ag: 280, base: 24, rng: 'big', boss: 1, uq: 'uq_dragon' },
  voidlord: { n: '심연의 군주', hp: 9000, atk: 52, def: 20, spd: 40, xp: 6000, g: [1200, 2000], drop: 'abyssgem', ag: 300, base: 32, rng: 'void', boss: 1, uq: 'uq_vlord' },
};
const BMON = ['slime', 'wolf', 'scorpion', 'spirit', 'zombie', 'imp', null, 'fox', 'mantis', 'shroom', 'golem', 'skeleton', 'voideye'];
const AFFIX = [{ n: '광폭한', atk: 1.35 }, { n: '거대한', hp: 1.6 }, { n: '신속한', spd: 1.5 }, { n: '불굴의', def: 1.8, hp: 1.2 }, { n: '흡혈의', ls: .35 }];
const NODES = {
  tree: { n: '나무', hp: 5, item: 'wood', a: [2, 3], gx: 4 }, rock: { n: '바위', hp: 6, item: 'stone', a: [2, 3], gx: 4 },
  ore: { n: '철광맥', hp: 8, item: 'iron', a: [1, 2], gx: 8, extra: 'stone' }, herb: { n: '약초', hp: 1, item: 'herb', a: [1, 2], gx: 3 },
  crystal: { n: '수정 결정', hp: 8, item: 'crystal', a: [1, 2], gx: 10 }, gold: { n: '금광맥', hp: 10, item: 'gold_ore', a: [1, 2], gx: 14 },
  pine: { n: '눈 덮인 전나무', hp: 5, item: 'wood', a: [2, 3], gx: 4 },
  blossom: { n: '벚나무', hp: 5, item: 'wood', a: [1, 2], gx: 6, extra: 'petal' },
  jtree: { n: '정글 나무', hp: 6, item: 'wood', a: [2, 3], gx: 6, extra: 'vine' },
  shroom: { n: '거대 버섯', hp: 4, item: 'spore', a: [1, 3], gx: 7 },
  prism: { n: '프리즘 군락', hp: 10, item: 'prism', a: [1, 2], gx: 16 },
  bones: { n: '뼈 무더기', hp: 4, item: 'bone', a: [1, 3], gx: 7 },
  voidc: { n: '공허 수정', hp: 12, item: 'voidshard', a: [1, 2], gx: 20 },
};
const xpNeed = lv => Math.floor(30 * Math.pow(lv, 1.6));
const gxpNeed = lv => Math.floor(20 * Math.pow(lv, 1.5));

/* ---------------- 자원 노드 ---------------- */
const NODE_TABLE = {
  [GRASS]: [['tree', .03], ['rock', .012], ['herb', .022]], [FOREST]: [['tree', .12], ['herb', .03], ['rock', .01]],
  [SAND]: [['rock', .02], ['gold', .01]], [SNOW]: [['crystal', .022], ['rock', .02], ['pine', .03]],
  [SWAMP]: [['herb', .045], ['tree', .04]], [ASH]: [['rock', .03], ['gold', .015], ['ore', .02]],
  [BLOSSOM]: [['blossom', .06], ['herb', .03], ['rock', .008]], [JUNGLE]: [['jtree', .13], ['herb', .04]],
  [MYCEL]: [['shroom', .07], ['herb', .02], ['rock', .01]], [CRYSTG]: [['prism', .04], ['crystal', .02], ['rock', .015]],
  [GRAVE]: [['bones', .03], ['rock', .02], ['ore', .015]], [VOIDG]: [['voidc', .035], ['rock', .01]],
};
const nodes = [];
for (let y = 3; y < H - 3; y++) for (let x = 3; x < W - 3; x++) {
  const i = y * W + x, t = tiles[i], b = biome[i];
  if (b === TOWN || !NODE_TABLE[t] || noSpawn[i]) continue;
  if (Math.hypot(x - CX, y - CY) < TOWN_R + 2) continue;
  const r = R(), d = Math.hypot((x - CX) / CX, (y - CY) / CY); let acc = 0, type = null;
  for (const [k, p] of NODE_TABLE[t]) { acc += p; if (r < acc) { type = k; break; } }
  if (type === 'rock' && R() < .12 + d * .4) type = 'ore';
  if (type) nodes.push({ id: nodes.length, k: type, x: x * TS + 8, y: y * TS + 12, hp: NODES[type].hp, alive: true, back: 0 });
}
const NG = 4, nodeGrid = new Map();
for (const n of nodes) { const k = (Math.floor(n.x / TS / NG)) + ',' + (Math.floor(n.y / TS / NG)); if (!nodeGrid.has(k)) nodeGrid.set(k, []); nodeGrid.get(k).push(n); }
function* nearNodes(x, y) { const gx = Math.floor(x / TS / NG), gy = Math.floor(y / TS / NG); for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) { const l = nodeGrid.get((gx + a) + ',' + (gy + b)); if (l) yield* l; } }
const nodeTiles = new Set(nodes.map(n => (n.x >> 4) + ',' + (n.y >> 4)));
function freeTile(minD, maxD, filter) {
  for (let k = 0; k < 5000; k++) {
    const x = 4 + Math.floor(R() * (W - 8)), y = 4 + Math.floor(R() * (H - 8)), i = y * W + x, d = Math.hypot((x - CX) / CX, (y - CY) / CY);
    if (!tWalk(x, y) || biome[i] === TOWN || noSpawn[i] || gladeSet.has(i) || d < minD || d > maxD || tiles[i] === ROAD || tiles[i] === BRIDGE) continue;
    if (nodeTiles.has(x + ',' + y) || (filter && !filter(x, y, i))) continue;
    nodeTiles.add(x + ',' + y); return { x, y, i, d };
  }
  return null;
}

/* ---------------- 상자 / 비석 / 제단 / 매장 보물 ---------------- */
const chests = [];
for (let k = 0; chests.length < 420 && k < 60000; k++) {
  const f = freeTile(.18, 2, (x, y) => chests.every(c => Math.abs(c.x / TS - x) > 9 || Math.abs(c.y / TS - y) > 9)); if (!f) break;
  const b = biome[f.i], tier = FORCED_PVP.has(b) ? 4 : Math.max(1, Math.min(4, 1 + Math.floor((f.d - .15) * 4.2)));
  chests.push({ id: chests.length, x: f.x * TS + 8, y: f.y * TS + 10, tier });
}
for (const g of glades) { g.chest = chests.length; chests.push({ id: chests.length, x: g.x * TS + 8, y: g.y * TS + 10, tier: 5, glade: g.id }); }
const GLADE_ITEM = ['hd_fairy', 'hd_bow', 'hd_cloak', 'hd_lantern', 'hd_boots'];
const LORE_TXT = [
  '「아르덴의 개척자들은 길이 끝나는 곳마다 보물을 묻었다. 발밑이 희미하게 반짝이면 그 자리를 파 보라.」',
  '「숲과 버섯이 우거진 깊은 곳, 금이 간 절벽은 벽이 아니라 문이다. 지도에 산으로 둘러싸인 빈터가 보인다면…」',
  '「황금빛 젤리는 겁이 많다. 꽃잎 날리는 들판 사이로 사람을 피해 달아난다.」',
  '「정예 괴물의 주머니에는 가끔 낡은 지도가 들어 있다. 지도는 묻힌 것을 가리킨다.」',
  '「다섯 비석을 모두 읽은 자에게, 세상 끝의 잊힌 제단이 모습을 드러내리라.」',
];
const lores = [];
{
  const used = new Set();
  for (let k = 0; k < 5; k++) {
    const f = freeTile(.3, .95, (x, y, i) => !used.has(biome[i]) && lores.every(l => Math.hypot(l.x / TS - x, l.y / TS - y) > 40)) || freeTile(.3, .95);
    used.add(biome[f.i]); lores.push({ id: k, x: f.x * TS + 8, y: f.y * TS + 12, t: LORE_TXT[k] });
  }
}
const altarF = freeTile(.75, .98) || freeTile(.5, 1);
const ALTAR = { x: altarF.x * TS + 8, y: altarF.y * TS + 12 };
const digs = [];
for (let k = 0; k < 70; k++) { const f = freeTile(.25, .98); if (!f) break; digs.push({ id: k, x: f.x * TS + 8, y: f.y * TS + 8, tier: Math.max(1, Math.min(4, 1 + Math.floor((f.d - .2) * 4.5))) }); }

/* ---------------- 시설 / 보스 둥지 ---------------- */
const ST = {
  fountain: { k: 'fountain', n: '치유의 샘', x: CX * TS, y: CY * TS + 3 * TS },
  board: { k: 'board', n: '모험가 길드 게시판', x: (CX - 5) * TS, y: (CY - 4) * TS },
  forge: { k: 'forge', n: '대장간', x: (CX + 5) * TS, y: (CY - 4) * TS },
  shop: { k: 'shop', n: '잡화 상인', x: (CX - 5) * TS, y: (CY + 4) * TS + 8 },
};
stations.unshift(...Object.values(ST), { k: 'waystone', n: '순간이동 비석', x: (CX + 5) * TS, y: (CY + 4) * TS + 8, v: -1 });
const SPAWN = { x: CX * TS + 24, y: (CY + 1) * TS + 8 };
function lairIn(b) {
  let best = -1, out = null;
  for (let y = 5; y < H - 5; y++) for (let x = 5; x < W - 5; x++) {
    const i = y * W + x; if (biome[i] !== b || BLOCK.has(tiles[i]) || gladeSet.has(i)) continue;
    let ok = true; for (let dy = -2; dy <= 2 && ok; dy++) for (let dx = -2; dx <= 2; dx++) if (BLOCK.has(tiles[(y + dy) * W + x + dx])) { ok = false; break; }
    if (!ok) continue; const d = Math.hypot(x - CX, y - CY); if (d > best) { best = d; out = { x: x * TS + 8, y: y * TS + 8 }; }
  }
  return out;
}
const BOSSES = [{ k: 'dragon', home: lairIn(VOLC), id: 0, back: Date.now() + 60_000, re: 6 * 60_000 }, { k: 'voidlord', home: lairIn(VOIDB), id: 0, back: Date.now() + 150_000, re: 8 * 60_000 }];

/* ---------------- 히든 업적 ---------------- */
const ACH = {
  wander: { n: '방랑자', d: '세계의 지역 절반을 발견했다', g: 500 },
  cartographer: { n: '세계 지도 제작자', d: '모든 지역을 발견했다', g: 5000 },
  gardener: { n: '비밀의 정원사', d: '가짜 절벽 너머의 숨은 정원을 찾았다', g: 800 },
  allgardens: { n: '정원의 주인', d: '숨은 정원 세 곳을 모두 찾았다', g: 3000 },
  scholar: { n: '고대 해독자', d: '다섯 비석을 모두 읽었다', g: 1000 },
  altar: { n: '제단의 계승자', d: '잊힌 제단에서 인장을 얻었다', g: 2000 },
  goldhunter: { n: '황금 사냥꾼', d: '황금 슬라임을 잡았다', g: 1000 },
  digger: { n: '보물 사냥꾼', d: '매장 보물을 5개 파냈다', g: 1500 },
  legend: { n: '전설 수집가', d: '고유 장비를 3개 손에 넣었다', g: 3000 },
  dragonslayer: { n: '용 사냥꾼', d: '고대 화염룡 토벌에 참여했다', g: 2000 },
  abyss: { n: '공허 정복자', d: '심연의 군주 토벌에 참여했다', g: 4000 },
  duelist: { n: '피의 결투가', d: 'PVP에서 10번 승리했다', g: 1500 },
  villager: { n: '마을 순례자', d: '모든 마을을 방문했다', g: 3000 },
  rarehunter: { n: '희귀종 사냥꾼', d: '희귀 몬스터를 쓰러뜨렸다', g: 2000 },
  mythic: { n: '신화의 주인', d: '신화 아이템을 손에 넣었다', g: 10000 },
};

/* ---------------- 상태 ---------------- */
let NID = 1;
const players = new Map(), monsters = new Map(), projs = new Map();
const regionPop = new Array(TOWN_RID + 1 + villages.length).fill(0);
let fxAll = [];
const T0 = Date.now(), DAY = 600_000;

/* ---------------- 유틸 ---------------- */
const send = (p, o) => { if (p.ws.readyState === 1) p.ws.send(JSON.stringify(o)); };
const note = (p, m, c) => send(p, { t: 'note', m, c: c || '#fff' });
const broadcast = o => { const s = JSON.stringify(o); for (const p of players.values()) if (p.ws.readyState === 1) p.ws.send(s); };
function fx(o) { fxAll.push(o); }
function addItem(p, id, n = 1, silent) {
  const it = ITEMS[id]; if (!it || n <= 0) return; p.inv[id] = (p.inv[id] || 0) + n; p.dirty = p.saveDirty = true;
  if (!silent) send(p, { t: 'loot', x: p.x, y: p.y - 18, s: `+${n} ${it.n}`, c: it.u ? '#ffb02a' : it.c });
  if (it.u) { p.uqs.add(id); if (p.uqs.size >= 3) ach(p, 'legend'); if (it.u === 3) ach(p, 'mythic'); }
}
function takeItem(p, id, n = 1) { if ((p.inv[id] || 0) < n) return false; p.inv[id] -= n; if (p.inv[id] <= 0) delete p.inv[id]; p.dirty = p.saveDirty = true; return true; }
function stats(p) {
  let atk = 6 + (p.lv - 1) * 3, def = Math.floor((p.lv - 1) * .8), mhp = 100 + (p.lv - 1) * 18;
  const f = { ls: 0, crit: 0, spd: 0, regen: 0, thorns: 0, gold: 0, xp: 0, multi: 0, dodge: 0, pierce: 0, luck: 0 };
  for (const s of ['weapon', 'armor', 'acc']) { const it = ITEMS[p.equip[s]]; if (!it) continue; atk += it.atk || 0; def += it.def || 0; mhp += it.hp || 0; if (it.fx) for (const k in it.fx) f[k] += it.fx[k]; }
  p.atk = atk; p.def = def; p.mhp = mhp; p.fx = f; if (p.hp > mhp) p.hp = mhp;
}
function giveXp(p, n) {
  if (p.lv >= MAXLV) return; p.xp += Math.round(n * (1 + (p.fx ? p.fx.xp : 0))); p.dirty = p.saveDirty = true;
  while (p.lv < MAXLV && p.xp >= xpNeed(p.lv)) { p.xp -= xpNeed(p.lv); p.lv++; stats(p); p.hp = p.mhp; fx({ k: 'lv', x: p.x, y: p.y, id: p.id }); note(p, `레벨 업! Lv.${p.lv}`, '#ffd24a'); if (p.lv % 5 === 0) broadcast({ t: 'chat', n: '📢', m: `${p.name}님이 Lv.${p.lv}에 도달했습니다!`, sys: 1 }); }
}
function giveGxp(p, n) { p.gxp += n; while (p.gxp >= gxpNeed(p.glv)) { p.gxp -= gxpNeed(p.glv); p.glv++; note(p, `채집 숙련도 상승! 채집 Lv.${p.glv}`, '#8ef08e'); } }
function dmgCalc(atk, def, crit = 0) { let d = atk * rnd(.85, 1.15) - def * .5; const c = Math.random() < .1 + crit; if (c) d *= 1.8; return { v: Math.max(1, Math.round(d)), crit: c }; }
function ach(p, id) {
  if (p.ach.has(id) || !ACH[id]) return; const a = ACH[id]; p.ach.add(id); p.title = a.n; p.gold += a.g; p.dirty = p.saveDirty = true;
  send(p, { t: 'ach', id, n: a.n, d: a.d, g: a.g });
  broadcast({ t: 'chat', n: '🏆', m: `${p.name}님이 히든 업적 「${a.n}」을(를) 달성했습니다!`, sys: 1 });
}
const MYTHIC = ['my_star', 'my_bow', 'my_armor', 'my_ring', 'my_crown', 'my_egg'];
function rollMythic(p, rate, how) { if (Math.random() >= rate) return; const it = pick(MYTHIC); addItem(p, it, 1); send(p, { t: 'uq', id: it }); broadcast({ t: 'chat', n: '🌈', m: `!!! ${p.name}님이 ${how} 신화 아이템 [${ITEMS[it].n}]을(를) 발견했습니다 !!!`, sys: 1, u: 3 }); }
function uniqueAnnounce(p, id, how) { broadcast({ t: 'chat', n: '✨', m: `${p.name}님이 ${how} [${ITEMS[id].n}]을(를) 손에 넣었습니다!`, sys: 1, u: 1 }); }

/* ---------------- 퀘스트 ---------------- */
function genQuest(p) {
  const lv = p.lv, q = { id: NID++, have: 0 };
  const mons = BMON.filter(k => k && MON[k].base <= lv + 2);
  const mats = ['wood', 'stone', 'herb', 'gel'].concat(lv >= 3 ? ['iron', 'hide', 'petal', 'foxfire'] : []).concat(lv >= 6 ? ['stinger', 'gold_ore', 'spore', 'vine'] : []).concat(lv >= 9 ? ['crystal', 'moss', 'blade', 'bone'] : []).concat(lv >= 12 ? ['prism'] : []).concat(lv >= 15 ? ['ember'] : []).concat(lv >= 18 ? ['voidshard'] : []);
  const undis = regions.filter(r => !p.disc.has(r.id) && r.b !== TOWN && BBASE[r.b] <= lv + 4);
  const r = Math.random();
  if (r < .34 || (r >= .74 && r < .86 && !undis.length)) { const k = pick(mons.slice(-4)); q.type = 'kill'; q.tg = k; q.need = ri(5, 10); q.title = `${MON[k].n} ${q.need}마리 처치`; }
  else if (r < .6) { const m = pick(mats.slice(-6)); q.type = 'gather'; q.tg = m; q.need = ri(6, 12); q.title = `${ITEMS[m].n} ${q.need}개 모으기`; }
  else if (r < .74) { q.type = 'elite'; q.need = lv >= 8 ? ri(1, 2) : 1; q.title = `정예 몬스터 ${q.need}마리 처치`; }
  else if (r < .86) { const g = pick(undis); q.type = 'explore'; q.tg = g.id; q.need = 1; q.title = `'${g.n}' 탐험하기`; }
  else if (r < .93 && lv >= 5) { q.type = 'pvp'; q.need = 1; q.title = `현상금 사냥: PVP 승리 1회`; }
  else if (lv >= 17) { q.type = 'boss'; q.need = 1; q.title = lv >= 26 && Math.random() < .5 ? '보스 토벌 (화염룡 또는 심연의 군주)' : `보스 토벌 (화염룡 또는 심연의 군주)`; }
  else { const k = pick(mons.slice(-2)); q.type = 'kill'; q.tg = k; q.need = ri(6, 12); q.title = `${MON[k].n} ${q.need}마리 처치`; }
  const mult = { kill: .3, gather: .28, elite: .45, explore: .35, pvp: .5, boss: 1.6 }[q.type];
  q.xp = Math.round(xpNeed(lv) * mult); q.gold = Math.round((12 + lv * 9) * (mult / .3) * rnd(.9, 1.2));
  if (Math.random() < .35) q.item = lv >= 10 ? 'hipotion' : 'potion';
  if (q.type === 'elite' && Math.random() < .3) q.item = 'tmap';
  return q;
}
function questEvent(p, type, tg, n = 1) {
  for (const q of p.quests.slice()) {
    if (q.type !== type) continue; if (q.tg !== undefined && q.tg !== tg) continue;
    q.have = Math.min(q.need, q.have + n); p.dirty = p.saveDirty = true;
    if (q.have >= q.need) {
      p.quests.splice(p.quests.indexOf(q), 1);
      giveXp(p, q.xp); p.gold += q.gold; if (q.item) addItem(p, q.item, q.item === 'tmap' ? 1 : 2, true);
      note(p, `퀘스트 완료: ${q.title}  (+${q.xp} XP, +${q.gold} G${q.item ? ', ' + ITEMS[q.item].n : ''})`, '#7fffd4');
      while (p.offers.length < 4) p.offers.push(genQuest(p));
    }
  }
}

/* ---------------- 몬스터 ---------------- */
function makeMonster(type, x, y, lvl, elite) {
  const d = MON[type], f = 1 + .09 * (lvl - 1), fa = 1 + .08 * (lvl - 1);
  const m = { id: NID++, k: type, x, y, hx: x, hy: y, lvl, elite: 0, hp: 0, mhp: Math.round(d.hp * f), atk: d.atk * fa, def: d.def * (1 + .06 * (lvl - 1)), spd: d.spd, xp: d.xp * (1 + .12 * (lvl - 1)), f: 1, cd: 0, rcd: 0, rcd2: 3, tgt: 0, wx: x, wy: y, wt: 0, contrib: new Map(), ls: 0, rg: regionAt(x, y), boss: !!d.boss };
  if (elite) { const a = Math.floor(Math.random() * AFFIX.length), A = AFFIX[a]; m.elite = a + 1; m.mhp = Math.round(m.mhp * 3.2 * (A.hp || 1)); m.atk *= 1.5 * (A.atk || 1); m.def *= 1.3 * (A.def || 1); m.spd *= (A.spd || 1); m.ls = A.ls || 0; m.xp *= 5; }
  if (d.flee) m.ttl = Date.now() + 150_000;
  m.hp = m.mhp; monsters.set(m.id, m); regionPop[m.rg]++;
  return m;
}
function trySpawn(rid) {
  const cx = rid % RW, cy = Math.floor(rid / RW);
  for (let k = 0; k < 12; k++) {
    const tx = cx * RC + Math.floor(Math.random() * RC), ty = cy * RC + Math.floor(Math.random() * RC), i = ty * W + tx;
    if (BLOCK.has(tiles[i]) || biome[i] === TOWN || noSpawn[i] || gladeSet.has(i)) continue;
    const x = tx * TS + 8, y = ty * TS + 8;
    let near = false; for (const p of players.values()) if (Math.hypot(p.x - x, p.y - y) < 170) { near = true; break; }
    if (near) continue;
    const b = biome[i]; let type = BMON[b]; if (!type) continue;
    if ((b === MEADOW || b === CHERRY) && Math.random() < .006) type = 'gslime';
    const d = normDist(x, y);
    const lvl = MON[type].base + Math.floor(d * 6) + (Math.random() < .3 ? 1 : 0);
    if (type !== 'gslime' && MON[type].rn && Math.random() < .004) {
      const m = makeMonster(type, x, y, lvl + 3, false); m.rare = 1; m.mhp = m.hp = Math.round(m.mhp * 6); m.atk *= 1.8; m.def *= 1.4; m.xp *= 15; m.ttl = Date.now() + 10 * 60_000;
      broadcast({ t: 'chat', n: '◆', m: `희귀 몬스터 [${MON[type].rn}]이(가) 「${regions[rid].n}」에 나타났습니다! (10분 뒤 사라짐)`, sys: 1, u: 4 }); return m;
    }
    return makeMonster(type, x, y, lvl, type !== 'gslime' && Math.random() < .07);
  }
}
const monOk = (x, y) => walk(x, y) && !inTown(x, y) && tileAt(x, y) !== FAKE;
function monMove(m, dx, dy, dt, sp) {
  const L = Math.hypot(dx, dy); if (L < .01) return; const s = (sp || m.spd) * dt;
  const nx = m.x + dx / L * s, ny = m.y + dy / L * s;
  if (monOk(nx, m.y)) m.x = nx; if (monOk(m.x, ny)) m.y = ny;
  if (Math.abs(dx) > .5) m.f = dx > 0 ? 1 : -1;
}
function removeMon(m) { monsters.delete(m.id); regionPop[m.rg]--; }
function killMonster(m, killer) {
  removeMon(m);
  fx({ k: 'die', x: m.x, y: m.y, b: m.boss ? 1 : 0, gold: m.k === 'gslime' ? 1 : 0 });
  const d = MON[m.k], now = Date.now();
  const contribs = [...m.contrib.entries()].filter(([id, t]) => now - t < 20000).map(([id]) => players.get(id)).filter(Boolean);
  if (killer && !contribs.includes(killer)) contribs.push(killer);
  for (const p of contribs) {
    let xp = m.xp; if (p.lv - m.lvl > 6 && !m.boss) xp *= .2;
    giveXp(p, xp);
    const g = Math.round(rnd(d.g[0], d.g[1]) * (1 + .05 * m.lvl) * (m.rare ? 20 : m.elite ? 5 : 1) * (1 + p.fx.gold)); p.gold += g;
    send(p, { t: 'loot', x: m.x, y: m.y - 22, s: `+${g} G`, c: '#ffd24a' });
    addItem(p, d.drop, m.boss ? ri(3, 5) : m.elite ? ri(3, 5) : m.k === 'gslime' ? 1 : (Math.random() < .75 ? ri(1, 2) : 0));
    if (Math.random() < (m.elite ? .5 : .07)) addItem(p, m.lvl >= 12 ? 'hipotion' : 'potion', 1);
    if (m.elite && Math.random() < .08) addItem(p, 'tmap', 1);
    // 고유 레어드롭
    const luck = 1 + p.fx.luck;
    const uqRate = (m.boss ? .25 : m.rare ? .4 : m.k === 'gslime' ? .35 : m.elite ? .06 : .01) * luck;
    if (d.uq && Math.random() < uqRate) { addItem(p, d.uq, 1); note(p, `★ 고유 장비 획득! [${ITEMS[d.uq].n}]`, '#ffb02a'); uniqueAnnounce(p, d.uq, `${m.elite ? '정예 ' : ''}${d.n}에게서`); send(p, { t: 'uq', id: d.uq }); }
    if (m.rare) { addItem(p, d.drop, ri(4, 8)); addItem(p, 'essence', ri(1, 3)); addItem(p, 'elixir', 2); const bonus = Math.round(g * 3); p.gold += bonus; }
    rollMythic(p, (m.boss ? 1 / 40 : m.rare ? 1 / 60 : m.k === 'gslime' ? 1 / 100 : m.elite ? 1 / 700 : 1 / 9000) * luck, `${m.rare ? '희귀 ' + d.rn : (m.elite ? '정예 ' : '') + d.n}에게서`);
    if (m.elite || m.boss || m.rare) {
      const pool = Object.keys(ITEMS).filter(k => ['weapon', 'armor', 'acc'].includes(ITEMS[k].t) && !ITEMS[k].u && ITEMS[k].lv <= m.lvl + 3 && ITEMS[k].lv >= m.lvl - 8);
      if (pool.length && Math.random() < (m.boss || m.rare ? 1 : .35)) { const it = pick(pool); addItem(p, it, 1); note(p, `${m.boss ? '보스' : m.rare ? '희귀' : '정예'} 전리품: ${ITEMS[it].n}!`, '#ffb02a'); }
      if (m.boss) addItem(p, 'elixir', 2);
    }
    questEvent(p, 'kill', m.k); if (m.elite) questEvent(p, 'elite'); if (m.boss) questEvent(p, 'boss');
    if (m.rare) ach(p, 'rarehunter'); if (m.k === 'gslime') ach(p, 'goldhunter'); if (m.k === 'dragon') ach(p, 'dragonslayer'); if (m.k === 'voidlord') ach(p, 'abyss');
    p.dirty = true;
  }
  if (m.boss) { const B = BOSSES.find(b => b.id === m.id); if (B) { B.id = 0; B.back = now + B.re; } broadcast({ t: 'chat', n: '📢', m: `${contribs.map(p => p.name).join(', ')} 님이 ${d.n}을(를) 쓰러뜨렸습니다!`, sys: 1 }); }
  else if (m.rare && killer) broadcast({ t: 'chat', n: '◆', m: `${contribs.map(p => p.name).join(', ')} 님이 희귀 몬스터 [${d.rn}]을(를) 쓰러뜨렸습니다!`, sys: 1, u: 4 });
  else if (m.k === 'gslime' && killer) broadcast({ t: 'chat', n: '💰', m: `${killer.name}님이 전설의 황금 슬라임을 잡았습니다!`, sys: 1 });
  else if (m.elite && killer) broadcast({ t: 'chat', n: '⚔', m: `${killer.name}님이 정예 [${AFFIX[m.elite - 1].n} ${d.n}]을(를) 처치했습니다.`, sys: 1 });
}
function hitMonster(m, p, atk) {
  if (!monsters.has(m.id)) return;
  const r = dmgCalc(atk, m.def, p.fx.crit); m.hp -= r.v; m.contrib.set(p.id, Date.now());
  if (p.fx.ls) { p.hp = Math.min(p.mhp, p.hp + r.v * p.fx.ls); p.dirty = true; }
  if (!m.tgt || Math.random() < .3) m.tgt = p.id;
  p.lastCombat = Date.now();
  fx({ k: 'dmg', x: m.x, y: m.y - 10, v: r.v, cr: r.crit ? 1 : 0, c: 'm', id: m.id });
  if (m.hp <= 0) killMonster(m, p);
}

/* ---------------- 플레이어 피해 / PVP ---------------- */
function canPvp(a, b) {
  if (a === b || a.dead || b.dead) return false;
  if (inTown(a.x, a.y) || inTown(b.x, b.y)) return false;
  if (FORCED_PVP.has(biomeAt(a.x, a.y)) && FORCED_PVP.has(biomeAt(b.x, b.y))) return true;
  return a.pvp && b.pvp;
}
function hurtPlayer(p, atk, src) {
  if (p.dead || inTown(p.x, p.y)) return;
  if (p.fx.dodge && Math.random() < p.fx.dodge) { fx({ k: 'miss', x: p.x, y: p.y - 16, id: p.id }); return; }
  const r = dmgCalc(atk, p.def, src && src.isP ? src.fx.crit : 0); p.hp -= r.v; p.lastCombat = Date.now(); p.dirty = true;
  fx({ k: 'dmg', x: p.x, y: p.y - 16, v: r.v, cr: r.crit ? 1 : 0, c: 'p', id: p.id });
  if (src && src.isP) { src.lastCombat = Date.now(); if (src.fx.ls) src.hp = Math.min(src.mhp, src.hp + r.v * src.fx.ls); }
  if (p.fx.thorns && src) {
    const back = Math.max(1, Math.round(r.v * p.fx.thorns));
    if (src.mon && monsters.has(src.mon.id)) { const m = src.mon; m.hp -= back; m.contrib.set(p.id, Date.now()); fx({ k: 'dmg', x: m.x, y: m.y - 10, v: back, c: 'm', id: m.id }); if (m.hp <= 0) killMonster(m, p); }
    else if (src.isP && !src.dead) { src.hp -= back; fx({ k: 'dmg', x: src.x, y: src.y - 16, v: back, c: 'p', id: src.id }); if (src.hp <= 0) killPlayer(src, p); }
  }
  if (p.hp <= 0) killPlayer(p, src);
}
function killPlayer(p, src) {
  if (p.dead) return;
  p.hp = 0; p.dead = true; p.respawnAt = Date.now() + 4000; p.deaths++; p.dirty = p.saveDirty = true;
  const lost = Math.floor(p.gold * .1); p.gold -= lost;
  fx({ k: 'die', x: p.x, y: p.y, b: 0 });
  if (src && src.isP) {
    src.gold += lost; src.kills++; src.dirty = src.saveDirty = true;
    giveXp(src, 20 + p.lv * 10);
    note(src, `${p.name}님을 쓰러뜨렸습니다! (+${lost} G)`, '#ff6a6a'); questEvent(src, 'pvp'); if (src.kills >= 10) ach(src, 'duelist');
    send(p, { t: 'dead', by: src.name, lost });
    broadcast({ t: 'chat', n: '☠', m: `${src.name}님이 ${p.name}님을 쓰러뜨렸습니다.`, sys: 1 });
  } else send(p, { t: 'dead', by: src ? (src.nm || '몬스터') : '알 수 없음', lost });
}

/* ---------------- 공격 / 채집 ---------------- */
function playerAttack(p, ang) {
  const now = Date.now(); const w = ITEMS[p.equip.weapon];
  const bow = w && w.bow; const cd = bow ? 520 : 360;
  if (now - p.lastAtk < cd || p.dead) return; p.lastAtk = now; p.aim = ang;
  fx({ k: 'sw', id: p.id, a: +ang.toFixed(2), bow: bow ? 1 : 0 });
  if (bow) {
    const spread = p.fx.multi ? [-.16, 0, .16] : [0];
    for (const s of spread) { const id = NID++, a = ang + s; projs.set(id, { id, k: 'arrow', x: p.x + Math.cos(a) * 8, y: p.y - 6 + Math.sin(a) * 8, vx: Math.cos(a) * 300, vy: Math.sin(a) * 300, life: 1.05, atk: p.atk * (s ? .7 : 1), own: p.id, op: 1, pierce: p.fx.pierce, hit: new Set() }); }
    return;
  }
  const reach = 30, ca = Math.cos(ang), sa = Math.sin(ang), cx = p.x, cy = p.y - 6;
  const inArc = (x, y, extra) => { const dx = x - cx, dy = y - cy, L = Math.hypot(dx, dy); if (L > reach + extra) return false; if (L < 8) return true; return (dx * ca + dy * sa) / L > .42; };
  let hitAny = false;
  for (const m of monsters.values()) { if (inArc(m.x, m.y - 4, m.boss ? 22 : 8)) { hitMonster(m, p, p.atk); hitAny = true; } }
  for (const o of players.values()) { if (o !== p && canPvp(p, o) && inArc(o.x, o.y - 6, 6)) { hurtPlayer(o, p.atk * .8, p); hitAny = true; } }
  if (!hitAny) {
    let best = null, bd = 1e9;
    for (const n of nearNodes(cx, cy)) { if (!n.alive) continue; const dd = Math.hypot(n.x - cx, n.y - 6 - cy); if (dd < reach + 4 && dd < bd && inArc(n.x, n.y - 6, 6)) { bd = dd; best = n; } }
    if (best) gatherHit(p, best);
  }
}
function gatherHit(p, n) {
  n.hp--; fx({ k: 'gat', x: n.x, y: n.y - 6, id: n.id });
  if (n.hp > 0) return;
  const d = NODES[n.k]; n.alive = false; n.back = Date.now() + rnd(40000, 65000);
  broadcast({ t: 'nd', id: n.id, a: 0 });
  let amt = ri(d.a[0], d.a[1]); if (Math.random() < p.glv * .05) amt++;
  addItem(p, d.item, amt); questEvent(p, 'gather', d.item, amt);
  if (d.extra && Math.random() < .6) { addItem(p, d.extra, 1); questEvent(p, 'gather', d.extra, 1); }
  if (n.k === 'herb' && Math.random() < .1) addItem(p, 'gel', 1);
  if (n.k === 'herb' && Math.random() < .0006 * (1 + p.fx.luck)) { addItem(p, 'my_clover', 1); send(p, { t: 'uq', id: 'my_clover' }); broadcast({ t: 'chat', n: '🍀', m: `!!! ${p.name}님이 약초 사이에서 [네잎 클로버]를 찾았습니다 !!!`, sys: 1, u: 3 }); }
  rollMythic(p, 1 / 25000 * (1 + p.fx.luck), '채집 중에');
  giveGxp(p, d.gx); giveXp(p, d.gx * .6);
}

/* ---------------- 저장 (서명된 세이브) ---------------- */
const sign = b => crypto.createHmac('sha256', SECRET).update(b).digest('hex');
function makeSave(p) {
  const o = { v: 2, sid: p.sid, name: p.name, hair: p.hair, shirt: p.shirt, lv: p.lv, xp: p.xp, glv: p.glv, gxp: p.gxp, gold: p.gold, inv: p.inv, equip: p.equip, quests: p.quests, offers: p.offers, disc: [...p.disc], kills: p.kills, deaths: p.deaths,
    lore: [...p.lore], dug: [...p.dug], gl: [...p.gl], ach: [...p.ach], title: p.title, marks: p.marks, uqs: [...p.uqs], ts: Date.now() };
  const b = Buffer.from(JSON.stringify(o)).toString('base64'); return { b, s: sign(b) };
}
function loadSave(sv) {
  try {
    if (!sv || typeof sv.b !== 'string' || typeof sv.s !== 'string' || sv.b.length > 300000) return null;
    const exp = sign(sv.b); if (exp.length !== sv.s.length || !crypto.timingSafeEqual(Buffer.from(exp), Buffer.from(sv.s))) return null;
    return JSON.parse(Buffer.from(sv.b, 'base64').toString());
  } catch { return null; }
}

/* ---------------- 접속 ---------------- */
const wss = new WebSocketServer({ server, maxPayload: 512 * 1024 });
function rle(a) { let o = ''; for (let i = 0; i < a.length;) { const c = a[i]; let j = i; while (j < a.length && a[j] === c) j++; o += String.fromCharCode(48 + c) + (j - i).toString(36) + '.'; i = j; } return o; }
const tileStr = rle(tiles), biomeStr = rle(biome);
const NODE_KEYS = Object.keys(NODES);
const cleanColor = c => /^#[0-9a-fA-F]{6}$/.test(c || '') ? c : null;
const WELCOME_STATIC = {
  W, H, TS, CX, CY, TOWN_R, RC, RW, RH, TOWN_RID, tiles: tileStr, biome: biomeStr, regions, biomeName: BIOME_NAME, forced: [...FORCED_PVP],
  nodeKeys: NODE_KEYS, nodes: nodes.map(n => String.fromCharCode(97 + NODE_KEYS.indexOf(n.k)) + ((n.y >> 4) * W + (n.x >> 4)).toString(36).padStart(4, '0')).join(''), chests: chests.map(c => [c.id, c.x, c.y, c.tier]),
  st: stations, villages: villages.map(v => ({ id: v.id, n: v.n, x: v.x, y: v.y, r: v.r, rid: v.rid })), houses, items: ITEMS, recipes: RECIPES, shop: SHOP, mons: Object.fromEntries(Object.entries(MON).map(([k, v]) => [k, { n: v.n, boss: v.boss || 0, rn: v.rn || '' }])), affix: AFFIX.map(a => a.n), nodeNames: Object.fromEntries(Object.entries(NODES).map(([k, v]) => [k, v.n])),
  bosses: BOSSES.map(b => ({ k: b.k, x: b.home && b.home.x, y: b.home && b.home.y })), lores: lores.map(l => [l.id, l.x, l.y]), altar: ALTAR,
  ach: Object.fromEntries(Object.entries(ACH).map(([k, v]) => [k, { n: v.n }])),
  rle: 1,
};

wss.on('connection', ws => {
  let p = null; let msgs = 0, msgT = Date.now();
  ws.on('message', raw => {
    const now = Date.now(); if (now - msgT > 1000) { msgT = now; msgs = 0; } if (++msgs > 80) return;
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m.t !== 'string') return;
    if (!p) { if (m.t === 'join') p = join(ws, m); return; }
    handle(p, m);
  });
  ws.on('close', () => { if (p) { players.delete(p.id); broadcast({ t: 'chat', n: '📢', m: `${p.name}님이 떠났습니다.`, sys: 1 }); } });
  ws.on('error', () => { });
});

function join(ws, m) {
  const sv = loadSave(m.save);
  let name = String((sv && sv.name) || m.name || '').replace(/[<>&"'`\\]/g, '').trim().slice(0, 12);
  if (!name) name = '모험가' + Math.floor(Math.random() * 999);
  for (const o of players.values()) if (o.name === name) { ws.send(JSON.stringify({ t: 'err', m: '이미 접속 중인 이름이에요. 다른 이름을 써 주세요.' })); return null; }
  const p = {
    id: NID++, ws, isP: 1, name, sid: (sv && sv.sid) || crypto.randomBytes(8).toString('hex'),
    hair: cleanColor(sv ? sv.hair : m.hair) || '#5a3a22', shirt: cleanColor(sv ? sv.shirt : m.shirt) || '#3a7bd5',
    x: SPAWN.x + rnd(-10, 10), y: SPAWN.y + rnd(-6, 6), f: 1, aim: 0, mv: 0,
    lv: 1, xp: 0, glv: 1, gxp: 0, gold: 30, inv: { potion: 3 }, equip: { weapon: 'wsword', armor: null, acc: null },
    quests: [], offers: [], disc: new Set([TOWN_RID]), kills: 0, deaths: 0,
    lore: new Set(), dug: new Set(), gl: new Set(), ach: new Set(), title: '', marks: [], uqs: new Set(),
    hp: 100, mhp: 100, atk: 1, def: 0, pvp: false, lastCombat: 0, lastAtk: 0, lastPot: 0, lastDash: 0, mb: 200, chestCd: {},
    dead: false, respawnAt: 0, dirty: true, saveDirty: true, region: TOWN_RID, lastChat: 0,
  };
  if (sv) {
    const num = (v, d, lo, hi) => Number.isFinite(v) ? Math.max(lo, Math.min(hi, v)) : d;
    const ids = (a, ok) => new Set(Array.isArray(a) ? a.filter(ok) : []);
    p.lv = num(sv.lv, 1, 1, MAXLV); p.xp = num(sv.xp, 0, 0, 1e9); p.glv = num(sv.glv, 1, 1, 999); p.gxp = num(sv.gxp, 0, 0, 1e9); p.gold = num(sv.gold, 0, 0, 1e10);
    p.inv = {}; for (const k in (sv.inv || {})) if (ITEMS[k]) p.inv[k] = num(sv.inv[k], 0, 0, 99999);
    for (const s of ['weapon', 'armor', 'acc']) { const it = sv.equip && sv.equip[s]; p.equip[s] = it && ITEMS[it] && ITEMS[it].t === s ? it : null; }
    if (Array.isArray(sv.quests)) p.quests = sv.quests.slice(0, 3); if (Array.isArray(sv.offers)) p.offers = sv.offers.slice(0, 4);
    if (Array.isArray(sv.disc)) for (const r of sv.disc) if (regions[r]) p.disc.add(r);
    p.kills = num(sv.kills, 0, 0, 1e9); p.deaths = num(sv.deaths, 0, 0, 1e9);
    p.lore = ids(sv.lore, i => lores[i]); p.dug = ids(sv.dug, i => digs[i]); p.gl = ids(sv.gl, i => glades[i]); p.ach = ids(sv.ach, i => ACH[i]); p.uqs = ids(sv.uqs, i => ITEMS[i] && ITEMS[i].u);
    p.title = typeof sv.title === 'string' && Object.values(ACH).some(a => a.n === sv.title) ? sv.title : '';
    if (Array.isArray(sv.marks)) p.marks = sv.marks.filter(i => digs[i] && !p.dug.has(i)).slice(0, 10);
  }
  while (p.offers.length < 4) p.offers.push(genQuest(p));
  stats(p); p.hp = p.mhp;
  players.set(p.id, p);
  ws.send(JSON.stringify({ t: 'welcome', id: p.id, x: p.x, y: p.y, tm: ((Date.now() - T0) % DAY) / DAY, dead: nodes.filter(n => !n.alive).map(n => n.id), ...WELCOME_STATIC }));
  send(p, { t: 'save', ...makeSave(p) }); p.saveDirty = false;
  broadcast({ t: 'chat', n: '📢', m: `${p.name}님이 접속했습니다. (Lv.${p.lv})`, sys: 1 });
  return p;
}

function nearSt(p, k, r = 48) { return stations.some(s => s.k === k && Math.hypot(p.x - s.x, p.y - s.y) < r); }

function handle(p, m) {
  const now = Date.now();
  switch (m.t) {
    case 'mv': {
      if (p.dead) return;
      const nx = +m.x, ny = +m.y; if (!Number.isFinite(nx) || !Number.isFinite(ny)) return;
      const dx = nx - p.x, dy = ny - p.y, dist = Math.hypot(dx, dy);
      let tx = nx, ty = ny, corr = false;
      if (dist > p.mb) { tx = p.x + dx / dist * p.mb; ty = p.y + dy / dist * p.mb; corr = true; }
      if (walk(tx, ty)) { p.mb -= Math.min(dist, p.mb); p.x = tx; p.y = ty; } else corr = true;
      if (corr) send(p, { t: 'pos', x: p.x, y: p.y });
      if (Number.isFinite(+m.a)) p.aim = +m.a; p.f = m.f === -1 ? -1 : 1; p.mv = m.w ? 1 : 0;
      const rg = regionAt(p.x, p.y);
      if (rg !== p.region) {
        p.region = rg;
        if (!p.disc.has(rg)) {
          p.disc.add(rg); const xp = 20 + p.lv * 8; giveXp(p, xp); p.gold += 10 + p.lv * 2; note(p, `새로운 지역 발견! 「${regions[rg].n}」 (+${xp} XP)`, '#9fd8ff'); questEvent(p, 'explore', rg); p.dirty = p.saveDirty = true;
          if (p.disc.size >= regions.length / 2) ach(p, 'wander'); if (p.disc.size >= regions.length) ach(p, 'cartographer');
          if (regions[rg].v !== undefined) { note(p, `마을 「${regions[rg].n}」에 도착했다! 순간이동 비석이 등록되었다.`, '#ffe08a'); if (villages.every(v => p.disc.has(v.rid))) ach(p, 'villager'); }
        }
      }
      const ti = (p.y / TS | 0) * W + (p.x / TS | 0);
      if (gladeSet.has(ti) && !p.inGlade) { p.inGlade = true; ach(p, 'gardener'); note(p, '…절벽 너머에 숨겨진 정원이 있었다!', '#a8ffd8'); } else if (!gladeSet.has(ti)) p.inGlade = false;
      return;
    }
    case 'tp': if (process.env.DEBUG_TP === '1') { p.x = +m.x; p.y = +m.y; send(p, { t: 'pos', x: p.x, y: p.y }); if (m.lv) { p.lv = m.lv | 0; stats(p); p.hp = p.mhp; p.dirty = true; } if (m.rare) { const mm = makeMonster(m.rare, p.x + 60, p.y, 12, false); mm.rare = 1; mm.mhp = mm.hp = mm.mhp * 6; mm.xp *= 15; } if (m.give) addItem(p, m.give, 1); } return;
    case 'warp': {
      if (p.dead || !nearSt(p, 'waystone', 44)) return; if (now - p.lastCombat < 8000) return note(p, '전투 중에는 순간이동할 수 없어요', '#faa');
      const to = m.v === -1 ? { x: CX * TS, y: (CY + 6) * TS + 8, rid: TOWN_RID } : villages[m.v | 0]; if (!to) return;
      const rid = to.rid, tx = m.v === -1 ? to.x : to.x * TS + 8, ty = m.v === -1 ? to.y : (to.y + 2) * TS + 8;
      if (!p.disc.has(rid)) return note(p, '아직 방문하지 않은 마을이에요', '#faa');
      const cost = 10 + Math.floor(Math.hypot(tx - p.x, ty - p.y) / TS / 4); if (p.gold < cost) return note(p, `골드가 부족해요 (${cost} G)`, '#faa');
      p.gold -= cost; fx({ k: 'warp', x: p.x, y: p.y }); p.x = tx; p.y = ty; p.mb = 200; send(p, { t: 'pos', x: p.x, y: p.y }); fx({ k: 'warp', x: p.x, y: p.y });
      note(p, `「${regions[rid].n}」(으)로 순간이동! (-${cost} G)`, '#9fd8ff'); p.dirty = true; return;
    }
    case 'dash': if (now - p.lastDash > 1100 && !p.dead) { p.lastDash = now; p.mb += 120; } return;
    case 'atk': if (Number.isFinite(+m.a)) playerAttack(p, +m.a); return;
    case 'pvp': {
      if (!p.pvp) { p.pvp = true; note(p, 'PVP 모드 ON — 다른 PVP 플레이어를 공격할 수 있어요 (마을 제외)', '#ff6a6a'); }
      else if (now - p.lastCombat < 8000) note(p, '전투 중에는 PVP를 끌 수 없어요 (8초 대기)', '#ffaaaa');
      else { p.pvp = false; note(p, 'PVP 모드 OFF', '#aaffaa'); }
      p.dirty = true; return;
    }
    case 'use': {
      const it = ITEMS[m.i]; if (!it || it.t !== 'use' || p.dead) return;
      if (it.map) {
        const left = digs.filter(d => !p.dug.has(d.id) && !p.marks.includes(d.id));
        if (!left.length) return note(p, '지도가 가리키는 곳을 이미 모두 알고 있어요', '#faa');
        if (!takeItem(p, m.i)) return;
        left.sort((a, b) => Math.hypot(a.x - p.x, a.y - p.y) - Math.hypot(b.x - p.x, b.y - p.y));
        const d = left[Math.floor(Math.random() * Math.min(3, left.length))]; p.marks.push(d.id); p.dirty = p.saveDirty = true;
        note(p, `지도에 붉은 X 표시가 떠올랐다! 「${regions[regionAt(d.x, d.y)].n}」 어딘가… (M 지도 확인)`, '#ffb070'); return;
      }
      if (now - p.lastPot < 900) return; if (!takeItem(p, m.i)) return note(p, '물약이 없어요', '#faa');
      p.lastPot = now; const h = Math.min(p.mhp - p.hp, it.heal); p.hp += h; fx({ k: 'dmg', x: p.x, y: p.y - 16, v: Math.round(h), c: 'h', id: p.id }); p.dirty = true; return;
    }
    case 'equip': {
      const it = ITEMS[m.i]; if (!it || !['weapon', 'armor', 'acc'].includes(it.t)) return;
      if (p.lv < it.lv) return note(p, `레벨 ${it.lv} 이상 장착 가능`, '#faa');
      if (!takeItem(p, m.i)) return; if (p.equip[it.t]) addItem(p, p.equip[it.t], 1, true); p.equip[it.t] = m.i; stats(p); p.dirty = p.saveDirty = true; return;
    }
    case 'unequip': { const s = m.s; if (!['weapon', 'armor', 'acc'].includes(s) || !p.equip[s]) return; addItem(p, p.equip[s], 1, true); p.equip[s] = null; stats(p); p.dirty = true; return; }
    case 'craft': {
      const r = RECIPES[m.r | 0]; if (!r) return; if (!nearSt(p, 'forge', 64)) return note(p, '대장간 근처에서만 제작할 수 있어요', '#faa');
      for (const k in r.need) if ((p.inv[k] || 0) < r.need[k]) return note(p, '재료가 부족해요', '#faa');
      for (const k in r.need) takeItem(p, k, r.need[k]); addItem(p, r.o, r.k || 1, true); note(p, `제작 완료: ${ITEMS[r.o].n}${r.k ? ' x' + r.k : ''}`, '#ffd24a'); fx({ k: 'craft', x: p.x, y: p.y - 10 }); giveXp(p, 3 + (ITEMS[r.o].lv || 1)); return;
    }
    case 'buy': { const price = SHOP[m.i]; const n = Math.max(1, Math.min(20, m.n | 0)); if (!price || !nearSt(p, 'shop', 64)) return; if (p.gold < price * n) return note(p, '골드가 부족해요', '#faa'); p.gold -= price * n; addItem(p, m.i, n, true); note(p, `${ITEMS[m.i].n} x${n} 구매`, '#ffd24a'); return; }
    case 'sell': { const it = ITEMS[m.i]; const n = Math.max(1, m.n | 0); if (!it || !nearSt(p, 'shop', 64)) return; const have = p.inv[m.i] || 0; const k = Math.min(have, n); if (!k) return; takeItem(p, m.i, k); p.gold += it.v * k; note(p, `${it.n} x${k} 판매 (+${it.v * k} G)`, '#ffd24a'); return; }
    case 'accept': {
      if (!nearSt(p, 'board', 64)) return note(p, '길드 게시판 앞에서 받을 수 있어요', '#faa');
      if (p.quests.length >= 3) return note(p, '퀘스트는 최대 3개까지 진행할 수 있어요', '#faa');
      const i = p.offers.findIndex(q => q.id === m.q); if (i < 0) return; const q = p.offers.splice(i, 1)[0];
      p.quests.push(q); p.offers.push(genQuest(p)); p.dirty = p.saveDirty = true; note(p, `퀘스트 수락: ${q.title}`, '#7fffd4'); return;
    }
    case 'abandon': { const i = p.quests.findIndex(q => q.id === m.q); if (i >= 0) { p.quests.splice(i, 1); p.dirty = p.saveDirty = true; } return; }
    case 'reroll': { if (!nearSt(p, 'board', 64)) return; if (now - (p.lastReroll || 0) < 20000) return note(p, '20초 후에 다시 새로고침할 수 있어요', '#faa'); p.lastReroll = now; p.offers = [0, 0, 0, 0].map(() => genQuest(p)); p.dirty = true; return; }
    case 'title': { const a = ACH[m.a]; if (a && p.ach.has(m.a)) { p.title = a.n; p.dirty = p.saveDirty = true; } else if (m.a === '') { p.title = ''; p.dirty = true; } return; }
    case 'open': {
      const c = chests[m.c | 0]; if (!c || p.dead) return; if (Math.hypot(c.x - p.x, c.y - p.y) > 34) return;
      if (c.tier === 5) { // 숨은 정원 상자 (캐릭터당 1회)
        const g = c.glade; if (p.gl.has(g)) return note(p, '텅 빈 이끼 낀 상자… 이미 보물을 가져갔다.', '#aaa');
        p.gl.add(g); const it = GLADE_ITEM[g % GLADE_ITEM.length]; addItem(p, it, 1); p.gold += 1500; addItem(p, 'elixir', 3);
        note(p, `숨은 정원의 보물! [${ITEMS[it].n}] (+1500 G)`, '#a8ffd8'); uniqueAnnounce(p, it, '숨은 정원에서'); send(p, { t: 'uq', id: it });
        if (p.gl.size >= glades.length) ach(p, 'allgardens'); fx({ k: 'chest', x: c.x, y: c.y, id: c.id }); p.dirty = p.saveDirty = true; return;
      }
      if ((p.chestCd[c.id] || 0) > now) return note(p, '이미 열어본 상자예요. 나중에 다시 채워져요.', '#faa');
      p.chestCd[c.id] = now + 8 * 60_000;
      const g = Math.round(ri(15, 30) * c.tier * c.tier * (1 + p.fx.gold)); p.gold += g; send(p, { t: 'loot', x: c.x, y: c.y - 20, s: `+${g} G`, c: '#ffd24a' });
      const mt = [[], ['wood', 'stone', 'herb', 'gel', 'petal'], ['hide', 'iron', 'herb', 'gel', 'foxfire', 'spore', 'vine'], ['crystal', 'moss', 'gold_ore', 'iron', 'stinger', 'blade', 'bone'], ['ember', 'gold_ore', 'crystal', 'prism', 'voidshard']][c.tier];
      for (let i = 0; i < 2; i++) addItem(p, pick(mt), ri(2, 4));
      addItem(p, c.tier >= 3 ? 'hipotion' : 'potion', ri(1, 2));
      if (Math.random() < .06) addItem(p, 'tmap', 1);
      if (Math.random() < .3) { const pool = Object.keys(ITEMS).filter(k => ['weapon', 'armor', 'acc'].includes(ITEMS[k].t) && !ITEMS[k].u && ITEMS[k].lv <= c.tier * 6 + 1 && ITEMS[k].lv >= c.tier * 6 - 7); if (pool.length) { const it = pick(pool); addItem(p, it, 1); note(p, `보물상자에서 ${ITEMS[it].n} 발견!`, '#ffb02a'); } }
      rollMythic(p, c.tier * .0003 * (1 + p.fx.luck), '보물상자에서');
      giveXp(p, 10 * c.tier * c.tier); fx({ k: 'chest', x: c.x, y: c.y, id: c.id }); p.dirty = p.saveDirty = true; return;
    }
    case 'lore': {
      const l = lores[m.l | 0]; if (!l || Math.hypot(l.x - p.x, l.y - p.y) > 40) return;
      send(p, { t: 'lore', id: l.id, txt: l.t, n: p.lore.has(l.id) ? p.lore.size : p.lore.size + 1 });
      if (!p.lore.has(l.id)) { p.lore.add(l.id); giveXp(p, 50 + p.lv * 10); p.dirty = p.saveDirty = true; if (p.lore.size >= lores.length) { ach(p, 'scholar'); note(p, `다섯 비석이 공명한다… 「${regions[regionAt(ALTAR.x, ALTAR.y)].n}」에 잊힌 제단이 나타났다!`, '#ffd88a'); } }
      return;
    }
    case 'altar': {
      if (p.lore.size < lores.length || Math.hypot(ALTAR.x - p.x, ALTAR.y - p.y) > 40) return;
      if (p.ach.has('altar')) return note(p, '제단은 고요하다. 이미 인장을 받았다.', '#aaa');
      addItem(p, 'hd_seal', 1); ach(p, 'altar'); uniqueAnnounce(p, 'hd_seal', '잊힌 제단에서'); send(p, { t: 'uq', id: 'hd_seal' }); fx({ k: 'chest', x: ALTAR.x, y: ALTAR.y, id: -1 }); return;
    }
    case 'dig': {
      let best = null, bd = 26; for (const d of digs) { if (p.dug.has(d.id)) continue; const dd = Math.hypot(d.x - p.x, d.y - p.y); if (dd < bd) { bd = dd; best = d; } }
      if (!best) return note(p, '여기에는 아무것도 묻혀 있지 않은 것 같다…', '#aaa');
      p.dug.add(best.id); p.marks = p.marks.filter(i => i !== best.id);
      const g = Math.round(ri(80, 200) * best.tier * best.tier * (1 + p.fx.gold)); p.gold += g; send(p, { t: 'loot', x: best.x, y: best.y - 20, s: `+${g} G`, c: '#ffd24a' });
      const mt = [[], ['iron', 'herb', 'petal'], ['gold_ore', 'foxfire', 'spore'], ['crystal', 'prism', 'bone'], ['ember', 'voidshard', 'prism']][best.tier];
      addItem(p, pick(mt), ri(3, 6)); addItem(p, 'hipotion', 2);
      if (Math.random() < .2) { addItem(p, 'hd_pirate', 1); uniqueAnnounce(p, 'hd_pirate', '땅속에서'); send(p, { t: 'uq', id: 'hd_pirate' }); }
      else if (Math.random() < .1) addItem(p, 'abyssgem', 1);
      rollMythic(p, 1 / 150 * (1 + p.fx.luck), '땅속 궤짝에서');
      giveXp(p, 60 * best.tier); note(p, '땅속에서 낡은 궤짝을 파냈다!', '#ffd24a'); fx({ k: 'dig', x: best.x, y: best.y });
      if (p.dug.size >= 5) ach(p, 'digger'); p.dirty = p.saveDirty = true; return;
    }
    case 'chat': {
      const s = String(m.m || '').replace(/[<>]/g, '').trim().slice(0, 100); if (!s || now - p.lastChat < 700) return; p.lastChat = now;
      broadcast({ t: 'chat', n: p.name, m: s, id: p.id, pvp: p.pvp ? 1 : 0 }); return;
    }
  }
}

/* ---------------- 게임 루프 ---------------- */
let last = Date.now(), tickN = 0;
setInterval(() => {
  const now = Date.now(), dt = Math.min(.1, (now - last) / 1000); last = now; tickN++;

  for (const p of players.values()) {
    p.mb = Math.min(280, p.mb + SPEED * 1.55 * (1 + p.fx.spd) * dt);
    if (p.dead) { if (now >= p.respawnAt) { p.dead = false; p.hp = p.mhp; p.x = SPAWN.x + rnd(-12, 12); p.y = SPAWN.y; p.mb = 200; send(p, { t: 'pos', x: p.x, y: p.y, rs: 1 }); p.dirty = true; } continue; }
    if (p.hp < p.mhp) {
      let reg = 0; const rg = 1 + p.fx.regen * 1.5;
      if (now - p.lastCombat > 6000) reg += p.mhp * .02 * rg * dt; else if (p.fx.regen) reg += p.mhp * .006 * dt;
      if (tickN % 5 === 0 ? (p.nearWell = stations.some(s => (s.k === 'fountain' || s.k === 'well') && Math.hypot(p.x - s.x, p.y - s.y) < 48)) : p.nearWell) reg += p.mhp * .2 * dt;
      if (reg) { p.hp = Math.min(p.mhp, p.hp + reg); if (tickN % 5 === 0) p.dirty = true; }
    }
  }

  if (tickN % 10 === 0) for (const n of nodes) if (!n.alive && now > n.back) { n.alive = true; n.hp = NODES[n.k].hp; broadcast({ t: 'nd', id: n.id, a: 1 }); }

  if (tickN % 20 === 0) {
    const act = new Set();
    for (const p of players.values()) { const rx = p.x / TS / RC | 0, ry = p.y / TS / RC | 0; for (let b = -2; b <= 2; b++) for (let a = -2; a <= 2; a++) { const x = rx + a, y = ry + b; if (x >= 0 && y >= 0 && x < RW && y < RH) act.add(y * RW + x); } }
    for (const r of act) { const cap = FORCED_PVP.has(regions[r].b) ? 9 : 11; if (regionPop[r] < cap) trySpawn(r); if (regionPop[r] < cap - 4) trySpawn(r); }
  }
  for (const B of BOSSES) if (!B.id && B.home && now > B.back) {
    const b = makeMonster(B.k, B.home.x, B.home.y, MON[B.k].base, false); B.id = b.id;
    broadcast({ t: 'chat', n: B.k === 'dragon' ? '🐉' : '👁', m: `${MON[B.k].n}이(가) 「${regions[regionAt(b.x, b.y)].n}」에서 깨어났습니다! (무법지대)`, sys: 1 });
  }

  // 몬스터 AI
  const plist = [...players.values()].filter(p => !p.dead);
  for (const m of monsters.values()) {
    if (m.ttl && now > m.ttl) { removeMon(m); continue; }
    let nearest = null, nd = 1e9;
    for (const p of plist) { const d = Math.hypot(p.x - m.x, p.y - m.y); if (d < nd) { nd = d; nearest = p; } }
    if (nd > 700) {
      m.tgt = 0; if (m.hp < m.mhp) m.hp = Math.min(m.mhp, m.hp + m.mhp * .1 * dt);
      if (nd > 1400 && !m.boss && !m.rare) { if (!m.farT) m.farT = now; else if (now - m.farT > 45000) removeMon(m); } continue;
    }
    m.farT = 0;
    const D = MON[m.k];
    if (D.flee) { // 황금 슬라임: 도망만 친다
      if (nearest && nd < D.ag) { monMove(m, m.x - nearest.x + rnd(-20, 20), m.y - nearest.y + rnd(-20, 20), dt); }
      else { m.wt -= dt; if (m.wt <= 0) { m.wt = rnd(1, 3); m.wx = m.hx + rnd(-60, 60); m.wy = m.hy + rnd(-60, 60); } monMove(m, m.wx - m.x, m.wy - m.y, dt, m.spd * .4); }
      continue;
    }
    let tgt = m.tgt ? players.get(m.tgt) : null;
    const homeD = Math.hypot(m.x - m.hx, m.y - m.hy);
    if (tgt && (tgt.dead || inTown(tgt.x, tgt.y) || Math.hypot(tgt.x - m.x, tgt.y - m.y) > D.ag * 2.4 || homeD > (m.boss ? 260 : 380))) { tgt = null; m.tgt = 0; m.ret = 1; }
    if (!tgt && !m.ret && nearest && nd < D.ag * (m.elite ? 1.2 : 1) && !inTown(nearest.x, nearest.y)) { tgt = nearest; m.tgt = nearest.id; }
    m.cd -= dt; m.rcd -= dt; m.rcd2 -= dt;
    if (tgt) {
      const dx = tgt.x - m.x, dy = (tgt.y - 4) - m.y, d = Math.hypot(dx, dy);
      const reach = m.boss ? 40 : m.k === 'golem' ? 22 : 18;
      if (m.k === 'voidlord' && m.rcd2 <= 0) { m.rcd2 = 3.6; for (let i = 0; i < 12; i++) { const a = i / 12 * Math.PI * 2, id = NID++; projs.set(id, { id, k: 'void', x: m.x, y: m.y - 10, vx: Math.cos(a) * 120, vy: Math.sin(a) * 120, life: 2.4, atk: m.atk * .6, own: m.id, op: 0, src: m }); } }
      if (D.rng && d > 50 && d < (m.boss ? 260 : 200)) {
        if (m.rcd <= 0) {
          m.rcd = m.boss ? 1.6 : (m.elite ? 1.4 : 2);
          const a = Math.atan2(dy, dx), spread = m.boss ? [-.3, -.15, 0, .15, .3] : m.elite ? [-.15, .15] : [0];
          for (const s of spread) { const id = NID++, sp = m.boss ? 170 : 150; projs.set(id, { id, k: D.rng, x: m.x, y: m.y - 6, vx: Math.cos(a + s) * sp, vy: Math.sin(a + s) * sp, life: 1.8, atk: m.atk * (m.boss ? .7 : .85), own: m.id, op: 0, src: m }); }
        }
        if (d > 120) monMove(m, dx, dy, dt, m.spd * .6); else if (Math.abs(dx) > .5) m.f = dx > 0 ? 1 : -1;
      } else if (d > reach) monMove(m, dx, dy, dt);
      else if (m.cd <= 0) { m.cd = m.elite ? .85 : 1.1; if (m.boss) m.cd = 1.3; fx({ k: 'bite', id: m.id }); hurtPlayer(tgt, m.atk, { nm: (m.elite ? AFFIX[m.elite - 1].n + ' ' : '') + D.n, mon: m }); if (m.ls && monsters.has(m.id)) m.hp = Math.min(m.mhp, m.hp + m.atk * m.ls); }
    } else if (m.ret) {
      monMove(m, m.hx - m.x, m.hy - m.y, dt, m.spd * 1.3); m.hp = Math.min(m.mhp, m.hp + m.mhp * .25 * dt);
      if (homeD < 12) { m.ret = 0; m.contrib.clear(); }
    } else {
      m.wt -= dt;
      if (m.wt <= 0) { m.wt = rnd(2, 5); m.wx = m.hx + rnd(-50, 50); m.wy = m.hy + rnd(-50, 50); }
      const dx = m.wx - m.x, dy = m.wy - m.y; if (Math.hypot(dx, dy) > 4) monMove(m, dx, dy, dt, m.spd * .35);
    }
  }

  // 투사체
  for (const pr of projs.values()) {
    pr.x += pr.vx * dt; pr.y += pr.vy * dt; pr.life -= dt;
    const tt = tileAt(pr.x, pr.y);
    if (pr.life <= 0 || tt === MOUNT || tt === FAKE) { projs.delete(pr.id); continue; }
    if (pr.op) {
      const owner = players.get(pr.own); if (!owner) { projs.delete(pr.id); continue; }
      let hit = false;
      for (const m of monsters.values()) if (!pr.hit.has(m.id) && Math.hypot(m.x - pr.x, m.y - 4 - pr.y) < (m.boss ? 26 : 10)) { pr.hit.add(m.id); hitMonster(m, owner, pr.atk); hit = true; break; }
      if (!hit) for (const o of players.values()) if (o !== owner && !pr.hit.has('p' + o.id) && canPvp(owner, o) && Math.hypot(o.x - pr.x, o.y - 6 - pr.y) < 9) { pr.hit.add('p' + o.id); hurtPlayer(o, pr.atk * .8, owner); hit = true; break; }
      if (hit && !pr.pierce) projs.delete(pr.id);
    } else {
      for (const o of plist) if (!o.dead && Math.hypot(o.x - pr.x, o.y - 6 - pr.y) < (pr.k === 'big' ? 12 : 9)) { const s = pr.src; hurtPlayer(o, pr.atk, { nm: s ? MON[s.k].n : '마법', mon: s }); projs.delete(pr.id); fx({ k: 'boom', x: pr.x, y: pr.y, kk: pr.k }); break; }
    }
  }

  // 스냅샷
  const tm = ((now - T0) % DAY) / DAY;
  const fxs = fxAll; fxAll = [];
  for (const p of players.values()) {
    if (p.ws.readyState !== 1) continue;
    const vx = 460, vy = 320, inV = (x, y) => Math.abs(x - p.x) < vx && Math.abs(y - p.y) < vy;
    const P = [], M = [], J = [], Dg = [];
    for (const o of players.values()) if (o === p || inV(o.x, o.y)) P.push([o.id, o.name, Math.round(o.x), Math.round(o.y), Math.ceil(o.hp), o.mhp, o.lv, o.pvp ? 1 : 0, o.hair, o.shirt, o.equip.weapon || '', o.equip.armor || '', o.f, +o.aim.toFixed(2), o.dead ? 1 : 0, o.mv, o.title || '']);
    for (const m of monsters.values()) if (inV(m.x, m.y) || (m.boss && Math.abs(m.x - p.x) < 900 && Math.abs(m.y - p.y) < 700)) M.push([m.id, m.k, Math.round(m.x), Math.round(m.y), Math.ceil(m.hp), m.mhp, m.lvl, m.elite, m.f, m.tgt ? 1 : 0, m.rare ? 1 : 0]);
    for (const pr of projs.values()) if (inV(pr.x, pr.y)) J.push([pr.id, pr.k, Math.round(pr.x), Math.round(pr.y), +Math.atan2(pr.vy, pr.vx).toFixed(2)]);
    if (tickN % 4 === 0) for (const d of digs) if (!p.dug.has(d.id) && Math.abs(d.x - p.x) < 70 && Math.abs(d.y - p.y) < 70) Dg.push([d.id, d.x, d.y]);
    const F = fxs.filter(f => f.x === undefined || inV(f.x, f.y) || f.id === p.id);
    const o = { t: 's', P, M, J, tm: +tm.toFixed(4) }; if (F.length) o.F = F; if (tickN % 4 === 0) o.D = Dg;
    p.ws.send(JSON.stringify(o));
    if (p.dirty) {
      p.dirty = false;
      const cds = {}; for (const k in p.chestCd) if (p.chestCd[k] > now) cds[k] = p.chestCd[k] - now;
      send(p, { t: 'me', lv: p.lv, xp: p.xp, xn: xpNeed(p.lv), hp: Math.ceil(p.hp), mhp: p.mhp, atk: p.atk, def: p.def, fx: p.fx, gold: p.gold, glv: p.glv, gxp: p.gxp, gxn: gxpNeed(p.glv), inv: p.inv, equip: p.equip, quests: p.quests, offers: p.offers, disc: [...p.disc], kills: p.kills, deaths: p.deaths, pvp: p.pvp, cds, dead: p.dead,
        lore: [...p.lore], gl: [...p.gl], ach: [...p.ach], title: p.title, marks: p.marks.map(i => [digs[i].x, digs[i].y]), dugN: p.dug.size, uqs: [...p.uqs] });
    }
  }
  if (tickN % 60 === 0) for (const p of players.values()) if (p.saveDirty) { p.saveDirty = false; send(p, { t: 'save', ...makeSave(p) }); }
  if (tickN % 60 === 30) {
    const l = [...players.values()].sort((a, b) => b.lv - a.lv || b.xp - a.xp).slice(0, 8).map(p => [p.name, p.lv, p.kills, p.pvp ? 1 : 0]);
    broadcast({ t: 'lb', l, n: players.size });
  }
}, 50);

if (process.env.DEBUG_TP === '1') module.exports = { glades, lores, ALTAR, digs, chests, BOSSES, tiles, BLOCK, W, H, CX, CY, villages, stations };
server.listen(PORT, () => console.log(`Pixel Realm Online v3 — http://localhost:${PORT}  (map ${W}x${H}, regions ${regions.length}, villages ${villages.length}, nodes ${nodes.length}, chests ${chests.length}, glades ${glades.length}, digs ${digs.length}, bosses ${BOSSES.filter(b => b.home).length})`));
