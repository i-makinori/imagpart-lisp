// 「Lisp」と「λ項」の2画面の計算を、手元のサーバー（Lean 版か Python 版）に差し替える。
// 元のページの処理が済んだ直後に動き、表示をサーバーの結果で上書きする。
// 使う側: lean/Exe/LabServer.lean と python/lab_server.py
{
const engine = document.currentScript.dataset.engine;
const $ = i => document.getElementById(i);
const fmt = (x, d = 3) => x === null ? '？' : (+x.toFixed(d)).toString().replace('-', '−');
const cstr = ([a, b]) => `${fmt(a)} ${b < 0 ? '−' : '+'} ${fmt(Math.abs(b))}i`;

function clear(cv) { const g = cv.getContext('2d'); g.fillStyle = '#160a08'; g.fillRect(0, 0, cv.width, cv.height); return g }
function plot(cv, pts, line, last) {
  const g = clear(cv), W = cv.width, H = cv.height;
  pts = pts.filter(p => p[0] !== null && p[1] !== null); if (!pts.length) return;
  const xs = pts.map(p => p[0]), ys = pts.map(p => p[1]), mm = a => a.reduce(([l, h], v) => [Math.min(l, v), Math.max(h, v)], [1e300, -1e300]);
  const [x0, x1] = mm(xs), [y0, y1] = mm(ys), r = Math.max(x1 - x0, y1 - y0, .2) / 2 * 1.25, cx = (x0 + x1) / 2, cy = (y0 + y1) / 2;
  const X = v => W / 2 + (v - cx) / r * W / 2, Y = v => H / 2 - (v - cy) / r * H / 2;
  g.strokeStyle = '#5b332c'; g.beginPath(); g.moveTo(X(0), 0); g.lineTo(X(0), H); g.moveTo(0, Y(0)); g.lineTo(W, Y(0)); g.stroke();
  if (line) { g.strokeStyle = '#a8776d'; g.beginPath(); pts.forEach((p, i) => i ? g.lineTo(X(p[0]), Y(p[1])) : g.moveTo(X(p[0]), Y(p[1]))); g.stroke() }
  pts.forEach((p, i) => { g.fillStyle = `hsl(${10 + 45 * i / pts.length} 100% ${45 + 35 * i / pts.length}%)`; g.beginPath(); g.arc(X(p[0]), Y(p[1]), 4, 0, 7); g.fill() });
  const q = pts[pts.length - 1], right = X(q[0]) > W * .6; g.strokeStyle = '#fff'; g.lineWidth = 3; g.beginPath(); g.arc(X(q[0]), Y(q[1]), 9, 0, 7); g.stroke(); g.lineWidth = 1;
  g.fillStyle = '#fff'; g.font = '18px sans-serif'; g.textAlign = right ? 'right' : 'left'; g.fillText(last, X(q[0]) + (right ? -14 : 14), Math.max(22, Y(q[1]) - 12)); g.textAlign = 'left';
  g.fillStyle = '#d9b3aa'; g.font = '15px sans-serif'; g.fillText(`中心 ${cstr([cx, cy])}　幅 ${fmt(2 * r)}`, 10, H - 10);
}

// 新しい要求を出したら、古い答えは捨てる
const latest = {};
async function ask(path, body, out, canvases) {
  const id = latest[path] = (latest[path] || 0) + 1;
  out.textContent = engine + ' で計算しています…'; canvases.forEach(clear);
  let r;
  try {
    const res = await fetch('api/' + path, { method: 'POST', headers: { 'X-Imagpart-Lisp': '1', 'Content-Type': 'text/plain; charset=utf-8' }, body });
    r = res.ok ? await res.json() : { error: `サーバーが受け付けませんでした（${res.status}）。入力が長すぎるかもしれません。` };
  } catch { r = { error: engine + ' のサーバーにつながりません。動いているか確かめてください。' } }
  if (latest[path] !== id) return null;
  if (r.error) { out.textContent = r.error; return null }
  return r;
}

async function lisp(self) {
  latest['lisp' + (1 - self)] = (latest['lisp' + (1 - self)] || 0) + 1;
  const out = $('lout'), r = await ask('lisp' + self, $('src').value, out, [$('lphase'), $('lorb')]); if (!r) return;
  out.textContent = `答え　${r.answer}\n歩数　${r.steps}${self ? '（Lisp の上の Lisp）' : ''}\n多項式　h(z) = ${r.poly}\n1点での値　h(z₀) = ${cstr(r.value)}　（z₀ = ${cstr(r.z0)}）\n渡した式　${r.terms[0]} 項、次数 ${r.degree}`;
  plot($('lorb'), r.points, false, '答え');
  const im = new Image(); im.onload = () => $('lphase').getContext('2d').drawImage(im, 0, 0); im.src = r.phase;
}

let time = 0;
async function lambda(steps) {
  time = steps;
  const out = $('lamout'), r = await ask('lambda', steps + '\n' + $('term').value, out, [$('lamorb')]); if (!r) return;
  time = r.time;
  out.textContent = `時刻　${r.time} δt\n項　${r.term}\n函数　h(z) = ${r.poly}\nh(z₀) = ${cstr(r.value)}${r.move === null ? '' : `\n前の1歩での動き　${r.move}`}\n${r.note}`;
  plot($('lamorb'), r.points, true, 'いま');
}

const on = (i, e, f) => $(i).addEventListener(e, f);
on('ev0', 'click', () => lisp(0)); on('ev1', 'click', () => lisp(1)); on('lpre', 'change', () => lisp(0));
on('lstep', 'click', () => lambda(time + 1)); on('lrun', 'click', () => lambda(time + 20)); on('lreset', 'click', () => lambda(0));
on('term', 'change', () => { time = 0; lambda(0) }); on('tpre', 'change', () => { time = 0; lambda(12) });

// 画面を開いたとき。元のページと同じ条件で、最初の計算をする
const done = {};
function route() {
  const h = location.hash.slice(1), k = h.indexOf('?'), v = k < 0 ? h : h.slice(0, k), q = new URLSearchParams(k < 0 ? '' : h.slice(k + 1));
  const shared = q.has(v === 'lisp' ? 'src' : 'term'); if (!shared && done[v]) return; done[v] = true;
  if (v === 'lisp') lisp(shared ? (q.get('on') === '1' ? 1 : 0) : 1);
  if (v === 'lam') lambda(8);
}
addEventListener('hashchange', route); route();

// 説明を、サーバー版の実際の動きに合わせる
document.title += `（${engine} 版）`; document.querySelector('h1').textContent += `（${engine} 版）`;
$('v-lisp').querySelector(':scope > .mute').textContent = `使える言葉：quote（'）atom eq car cdr cons cond lambda label。この画面の計算は、多項式の上で ${engine} が実行しています。多項式の上ではアトムの car / cdr もエラーにならず、S式でない多項式が答えになることがあります。`;
const note = document.createElement('p'); note.className = 'mute'; note.textContent = `この画面の簡約は、多項式の上で ${engine} が実行しています。`; $('v-lam').append(note);
const f = document.querySelector('footer p.mute'); f.textContent = f.textContent.replace('計算はこのブラウザの中だけで行い、入力をどこかへ送ることはありません。', `「Lisp」と「λ項」の入力は、手元のパソコンで動いている ${engine} のサーバーにだけ送ります。ほかの画面の計算は、このブラウザの中だけで行います。`);
}
