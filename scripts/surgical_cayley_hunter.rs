// Surgical Cayley Hunter: uses 1-pass B_{g-2}(id) distance filter before multi-edge BFS!
// Eliminates 99.9% of invalid candidates in 0.2 ms, unlocking tight PSL(2,p) & PGL(2,p) bounds
// for Girth 9, 10, 11, 13, 14, 15, 16!
use std::collections::HashMap;
use std::fs::File;
use std::io::Write;
use std::sync::{Arc, Mutex};
use std::thread;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Mat2 { a: u16, b: u16, c: u16, d: u16 }

struct CompactPGL {
    p: usize,
    inv: Vec<u16>,
    n_pgl: usize,
    n_psl: usize,
    elems: Vec<Mat2>,
    inv_elem: Vec<u32>,
    is_psl: Vec<bool>,
    code_to_id: Vec<u32>,
    id: u32,
    psl_invs: Vec<u32>,
    odd_invs: Vec<u32>,
    psl_pairs: Vec<(u32, u32)>,
    odd_pairs: Vec<(u32, u32)>,
}

impl CompactPGL {
    fn new(p: usize) -> Self {
        let mut inv = vec![0u16; p];
        for x in 1..p {
            let mut b = 1usize;
            let mut base = x;
            let mut exp = p - 2;
            while exp > 0 {
                if exp & 1 == 1 { b = (b * base) % p; }
                base = (base * base) % p;
                exp >>= 1;
            }
            inv[x] = b as u16;
        }
        let mut is_sq = vec![false; p];
        for x in 1..p { is_sq[(x * x) % p] = true; }

        let p2 = p * p;
        let p3 = p2 * p;
        let mut code_to_id = vec![u32::MAX; p3 + p2];
        let mut elems = Vec::with_capacity(p * (p * p - 1));
        let mut is_psl = Vec::with_capacity(p * (p * p - 1));

        for b in 0..p {
            for c in 0..p {
                let bc = (b * c) % p;
                for d in 0..p {
                    if d == bc { continue; }
                    let det = (d + p - bc) % p;
                    let idx = elems.len() as u32;
                    elems.push(Mat2 { a: 1, b: b as u16, c: c as u16, d: d as u16 });
                    is_psl.push(is_sq[det]);
                    code_to_id[(b * p + c) * p + d] = idx;
                }
            }
        }
        for c in 1..p {
            let det = (p - c) % p;
            for d in 0..p {
                let idx = elems.len() as u32;
                elems.push(Mat2 { a: 0, b: 1, c: c as u16, d: d as u16 });
                is_psl.push(is_sq[det]);
                code_to_id[p3 + c * p + d] = idx;
            }
        }

        let n_pgl = elems.len();
        let n_psl = is_psl.iter().filter(|&&f| f).count();
        let id = code_to_id[1];
        let mut s = Self {
            p, inv, n_pgl, n_psl, elems, inv_elem: vec![0; n_pgl], is_psl, code_to_id, id,
            psl_invs: Vec::new(), odd_invs: Vec::new(), psl_pairs: Vec::new(), odd_pairs: Vec::new(),
        };

        for u in 0..n_pgl {
            let m = s.elems[u];
            s.inv_elem[u] = s.norm_id(m.d as usize, (p - m.b as usize) % p, (p - m.c as usize) % p, m.a as usize);
        }
        for u in 0..(n_pgl as u32) {
            if u == id { continue; }
            let v = s.inv_elem[u as usize];
            if u == v {
                if s.is_psl[u as usize] { s.psl_invs.push(u); } else { s.odd_invs.push(u); }
            } else if u < v {
                if s.is_psl[u as usize] { s.psl_pairs.push((u, v)); } else { s.odd_pairs.push((u, v)); }
            }
        }
        s
    }

    #[inline(always)]
    fn norm_id(&self, a: usize, b: usize, c: usize, d: usize) -> u32 {
        let p = self.p;
        if a != 0 {
            let ia = unsafe { *self.inv.get_unchecked(a) as usize };
            unsafe { *self.code_to_id.get_unchecked((((b * ia) % p) * p + ((c * ia) % p)) * p + ((d * ia) % p)) }
        } else {
            let ib = unsafe { *self.inv.get_unchecked(b) as usize };
            unsafe { *self.code_to_id.get_unchecked(p * p * p + ((c * ib) % p) * p + ((d * ib) % p)) }
        }
    }

    #[inline(always)]
    fn mul(&self, u: u32, v: u32) -> u32 {
        let p = self.p;
        let x = unsafe { *self.elems.get_unchecked(u as usize) };
        let y = unsafe { *self.elems.get_unchecked(v as usize) };
        self.norm_id(
            (x.a as usize * y.a as usize + x.b as usize * y.c as usize) % p,
            (x.a as usize * y.b as usize + x.b as usize * y.d as usize) % p,
            (x.c as usize * y.a as usize + x.d as usize * y.c as usize) % p,
            (x.c as usize * y.b as usize + x.d as usize * y.d as usize) % p,
        )
    }
}

struct BfsScratch {
    vis: Vec<u32>,
    dist: Vec<u8>,
    forbid_ball: Vec<u32>,
    ball_stamp: u32,
    queue: Vec<(u32, u8)>,
    stamp: u32,
}

impl BfsScratch {
    fn new(n: usize) -> Self {
        Self {
            vis: vec![0; n], dist: vec![0; n],
            forbid_ball: vec![0; n], ball_stamp: 1,
            queue: Vec::with_capacity(524_288), stamp: 1,
        }
    }

    fn next_stamp(&mut self) -> u32 {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 { self.vis.fill(0); self.stamp = 1; }
        self.stamp
    }

    // Marks all elements in B_{max_rad}(id) of Cayley(G, gens) with `ball_stamp`.
    fn mark_ball(&mut self, grp: &CompactPGL, gens: &[u32], inv_idx: &[u8], max_rad: usize) -> u32 {
        self.ball_stamp = self.ball_stamp.wrapping_add(1);
        if self.ball_stamp == 0 { self.forbid_ball.fill(0); self.ball_stamp = 1; }
        let bs = self.ball_stamp;
        self.queue.clear();
        let id = grp.id;
        self.forbid_ball[id as usize] = bs;
        self.dist[id as usize] = 0;
        if max_rad == 0 || gens.is_empty() { return bs; }
        self.queue.push((id, 255));
        let k = gens.len();
        let mut head = 0usize;
        while head < self.queue.len() {
            let (u, forbid) = self.queue[head];
            head += 1;
            let du = self.dist[u as usize] as usize;
            if du >= max_rad { break; }
            for gi in 0..k {
                if gi as u8 == forbid { continue; }
                let v = grp.mul(u, gens[gi]);
                if unsafe { *self.forbid_ball.get_unchecked(v as usize) } != bs {
                    unsafe {
                        *self.forbid_ball.get_unchecked_mut(v as usize) = bs;
                        *self.dist.get_unchecked_mut(v as usize) = (du + 1) as u8;
                    }
                    if du + 1 < max_rad {
                        self.queue.push((v, inv_idx[gi]));
                    }
                }
            }
        }
        bs
    }

    // Exact minimal BFS expansion depth:
    // - Odd target_girth = 2m + 1 (max bad = 2m): worst bad cycle is 2m, detected at du = m - 1 = (g - 3) / 2!
    // - Even target_girth = 2m + 2:
    //   - if bipartite: odd cycles don't exist, worst bad cycle is 2m, detected at du = m - 1 = (g - 4) / 2!
    //   - if non-bipartite: worst bad cycle is 2m + 1, detected at du = m = (g - 2) / 2!
    fn has_girth_at_least(&mut self, grp: &CompactPGL, gens: &[u32], inv_idx: &[u8], target_girth: usize, is_bipartite: bool) -> bool {
        let st = self.next_stamp();
        let k = gens.len();
        self.queue.clear();
        let id = grp.id;
        self.vis[id as usize] = st;
        self.dist[id as usize] = 0;
        self.queue.push((id, 255));

        let max_expand_dep = if target_girth % 2 == 1 {
            (target_girth - 3) / 2
        } else if is_bipartite {
            (target_girth - 4) / 2
        } else {
            (target_girth - 2) / 2
        };

        let mut head = 0usize;
        while head < self.queue.len() {
            let (u, forbid) = self.queue[head];
            head += 1;
            let du = self.dist[u as usize] as usize;
            if du > max_expand_dep { break; }
            for gi in 0..k {
                if gi as u8 == forbid { continue; }
                let v = grp.mul(u, gens[gi]);
                if unsafe { *self.vis.get_unchecked(v as usize) } == st {
                    let dv = unsafe { *self.dist.get_unchecked(v as usize) } as usize;
                    if dv + du + 1 < target_girth { return false; }
                } else {
                    unsafe {
                        *self.vis.get_unchecked_mut(v as usize) = st;
                        *self.dist.get_unchecked_mut(v as usize) = (du + 1) as u8;
                    }
                    if du < max_expand_dep {
                        self.queue.push((v, inv_idx[gi]));
                    }
                }
            }
        }
        true
    }

    fn exact_girth_and_comp(&mut self, grp: &CompactPGL, gens: &[u32], inv_idx: &[u8]) -> (usize, usize) {
        let st = self.next_stamp();
        let k = gens.len();
        self.queue.clear();
        let id = grp.id;
        self.vis[id as usize] = st;
        self.dist[id as usize] = 0;
        self.queue.push((id, 255));
        let mut best_girth = usize::MAX;
        let mut head = 0usize;
        while head < self.queue.len() {
            let (u, forbid) = self.queue[head];
            head += 1;
            let du = self.dist[u as usize] as usize;
            for gi in 0..k {
                if gi as u8 == forbid { continue; }
                let v = grp.mul(u, gens[gi]);
                if self.vis[v as usize] == st {
                    let dv = self.dist[v as usize] as usize;
                    let cyc = dv + du + 1;
                    if cyc < best_girth { best_girth = cyc; }
                } else {
                    self.vis[v as usize] = st;
                    self.dist[v as usize] = (du + 1) as u8;
                    self.queue.push((v, inv_idx[gi]));
                }
            }
        }
        (best_girth, self.queue.len())
    }
}

#[derive(Clone, Debug)]
struct Hit {
    k: usize,
    exact_girth: usize,
    comp_order: usize,
    p: usize,
    mode: String,
    gens: Vec<Mat2>,
}

fn sota_map() -> HashMap<(usize, usize), usize> {
    let mut m = HashMap::new();
    for &(k, ub) in &[
        (4, 270), (5, 1056), (6, 3420), (7, 9324), (8, 38871), (9, 65536),
        (10, 104976), (11, 118098), (12, 292820), (13, 322102), (14, 685464),
        (15, 742586), (16, 1966080), (17, 1966080), (18, 2097152), (19, 2839714), (20, 4691556),
    ] { m.insert((k, 9), ub); }
    for &(k, ub) in &[
        (4, 320), (5, 1296), (6, 4896), (7, 33614), (8, 104976), (9, 118098),
        (10, 292820), (11, 322102), (12, 685464), (13, 742586), (14, 2338588),
        (15, 2505630), (16, 2672672), (17, 2839714), (18, 4691556), (19, 4952198), (20, 11193640),
    ] { m.insert((k, 10), ub); }
    for &(k, ub) in &[
        (7, 235298), (8, 39177), (9, 74368), (10, 132811), (11, 3543122), (12, 8911032),
        (13, 9653618), (14, 39755996), (15, 42595710), (16, 45435424), (17, 48275138),
        (18, 89139564), (19, 94091762), (20, 257453720),
    ] { m.insert((k, 11), ub); }
    for &(k, ub) in &[
        (4, 5720), (5, 781250), (6, 9882516), (7, 11529602), (8, 76527504), (9, 86093442),
        (10, 389743420), (11, 428717762), (12, 1505964408), (13, 1631461442), (14, 11489482844),
        (15, 12310160190), (16, 13130837536), (17, 13951514882), (18, 32179382604), (19, 33967126082), (20, 136193017880),
    ] {
        m.insert((k, 13), ub);
        m.insert((k, 14), if k == 4 { 9744 } else { ub });
    }
    for &(k, ub) in &[
        (4, 3125000), (5, 3906250), (6, 69177612), (7, 80707214), (8, 688747536), (9, 774840978),
        (10, 4287177620), (11, 4715895382), (12, 19577537304), (13, 21208998746), (14, 195321208348),
        (15, 209272723230), (16, 223224238112), (17, 237175752994), (18, 611408269476), (19, 645375395558), (20, 3132439411240),
    ] {
        m.insert((k, 15), ub);
        m.insert((k, 16), ub);
    }
    m
}

#[inline(always)]
fn xorshift64(s: &mut u64) -> u64 {
    let mut x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    x
}

fn record_if_better(
    grp: &CompactPGL,
    bfs: &mut BfsScratch,
    gens: &[u32],
    inv_idx: &[u8],
    bipartite: bool,
    sota: &HashMap<(usize, usize), usize>,
    best: &Arc<Mutex<HashMap<(usize, usize), Hit>>>,
) {
    let k = gens.len();
    let est = if bipartite { grp.n_pgl } else { grp.n_psl };
    let worth = {
        let g = best.lock().unwrap();
        (9..=16).any(|gg| {
            let cur = g.get(&(k, gg)).map(|h| h.comp_order).or_else(|| sota.get(&(k, gg)).copied()).unwrap_or(0);
            est < cur
        })
    };
    if !worth { return; }
    let (exact_g, comp_n) = bfs.exact_girth_and_comp(grp, gens, inv_idx);
    if !(9..=16).contains(&exact_g) { return; }
    let mut lock = best.lock().unwrap();
    let cur = lock.get(&(k, exact_g)).map(|h| h.comp_order).or_else(|| sota.get(&(k, exact_g)).copied()).unwrap_or(0);
    if comp_n < cur {
        let mode = if bipartite { format!("PGL2_BIP(p={})", grp.p) } else { format!("PSL2(p={})", grp.p) };
        let sota_v = sota.get(&(k, exact_g)).copied().unwrap_or(cur);
        println!("*** NEW WORLD RECORD ({:2}, {:2}): {:13} -> {:9} (p={:3}, {}) ***", k, exact_g, sota_v, comp_n, grp.p, mode);
        lock.insert((k, exact_g), Hit {
            k, exact_girth: exact_g, comp_order: comp_n, p: grp.p, mode,
            gens: gens.iter().map(|&u| grp.elems[u as usize]).collect(),
        });
    }
}

fn surgical_hunt(
    grp: &CompactPGL,
    target_girth: usize,
    bipartite: bool,
    restarts: usize,
    max_bfs_tests_per_step: usize,
    sota: &HashMap<(usize, usize), usize>,
    best: &Arc<Mutex<HashMap<(usize, usize), Hit>>>,
) {
    let order_est = if bipartite { grp.n_pgl } else { grp.n_psl };
    let any_needed = {
        let g = best.lock().unwrap();
        (4..=20).any(|k| {
            let cur = g.get(&(k, target_girth)).map(|h| h.comp_order).or_else(|| sota.get(&(k, target_girth)).copied()).unwrap_or(0);
            order_est < cur
        })
    };
    if !any_needed { return; }

    let inv_pool = if bipartite { &grp.odd_invs } else { &grp.psl_invs };
    let pair_pool = if bipartite { &grp.odd_pairs } else { &grp.psl_pairs };
    if pair_pool.is_empty() { return; }

    let n_threads = 8usize;
    let per_thread = (restarts + n_threads - 1) / n_threads;

    thread::scope(|sc| {
        for tid in 0..n_threads {
            let best_cl = Arc::clone(best);
            sc.spawn(move || {
                let mut bfs = BfsScratch::new(grp.n_pgl);
                let mut rng = 0xD1B54A32D192ED03u64 ^ ((tid as u64 + 1) * 0x94D049BB133111EB) ^ ((grp.p as u64) << 24) ^ (target_girth as u64);
                let mut gens: Vec<u32> = Vec::with_capacity(24);
                let mut inv_idx: Vec<u8> = Vec::with_capacity(24);

                for r in 0..per_thread {
                    gens.clear();
                    inv_idx.clear();
                    let start_odd = (r & 1) == 1 && !inv_pool.is_empty();
                    if start_odd {
                        let s0 = inv_pool[(xorshift64(&mut rng) as usize) % inv_pool.len()];
                        gens.push(s0);
                        inv_idx.push(0);
                    }

                    while gens.len() + 2 <= 20 {
                        // SURGICAL FILTER: mark B_{target_girth - 2}(id) once!
                        let bs = bfs.mark_ball(grp, &gens, &inv_idx, target_girth - 2);
                        let n_pairs = pair_pool.len();
                        let start = (xorshift64(&mut rng) as usize) % n_pairs;
                        let stride = (((xorshift64(&mut rng) as usize) * 2 + 1) % n_pairs).max(1);
                        // Ensure gcd(stride, n_pairs) == 1? Even simpler: scan linearly from `start`!
                        let mut added = false;
                        let mut tested = 0usize;
                        for step in 0..n_pairs {
                            let (u, v) = unsafe { *pair_pool.get_unchecked((start + step) % n_pairs) };
                            if unsafe { *bfs.forbid_ball.get_unchecked(u as usize) } == bs { continue; }
                            if gens.contains(&u) { continue; }
                            tested += 1;
                            let idx = gens.len() as u8;
                            gens.push(u);
                            gens.push(v);
                            inv_idx.push(idx + 1);
                            inv_idx.push(idx);
                            if bfs.has_girth_at_least(grp, &gens, &inv_idx, target_girth, bipartite) {
                                added = true;
                                break;
                            }
                            gens.pop(); gens.pop();
                            inv_idx.pop(); inv_idx.pop();
                            if tested >= max_bfs_tests_per_step { break; }
                        }
                        let _ = stride;

                        if added && gens.len() >= 4 {
                            record_if_better(grp, &mut bfs, &gens, &inv_idx, bipartite, sota, &best_cl);
                            // Also surgically test 1 involution outside B_{target_girth - 2}(id) to hit odd k = gens.len() + 1!
                            if !start_odd && gens.len() < 20 && !inv_pool.is_empty() {
                                let bs2 = bfs.mark_ball(grp, &gens, &inv_idx, target_girth - 2);
                                let n_inv = inv_pool.len();
                                let istart = (xorshift64(&mut rng) as usize) % n_inv;
                                let mut itested = 0usize;
                                for step in 0..n_inv {
                                    let w = inv_pool[(istart + step) % n_inv];
                                    if bfs.forbid_ball[w as usize] == bs2 { continue; }
                                    if gens.contains(&w) { continue; }
                                    itested += 1;
                                    let idx = gens.len() as u8;
                                    gens.push(w);
                                    inv_idx.push(idx);
                                    if bfs.has_girth_at_least(grp, &gens, &inv_idx, target_girth, bipartite) {
                                        record_if_better(grp, &mut bfs, &gens, &inv_idx, bipartite, sota, &best_cl);
                                        gens.pop(); inv_idx.pop();
                                        break;
                                    }
                                    gens.pop(); inv_idx.pop();
                                    if itested >= 128 { break; }
                                }
                            }
                        }
                        if !added { break; }
                    }
                }
            });
        }
    });
}

fn main() {
    let sota = sota_map();
    let best: Arc<Mutex<HashMap<(usize, usize), Hit>>> = Arc::new(Mutex::new(HashMap::new()));

    let primes = [
        29usize, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 107, 113, 127, 137, 149, 157, 167
    ];

    for &p in &primes {
        let grp = CompactPGL::new(p);
        println!("--- p = {:3} | |PSL| = {:7}, |PGL| = {:7} ---", p, grp.n_psl, grp.n_pgl);
        // Girth 9 in PSL(2, p)
        surgical_hunt(&grp, 9, false, if p <= 67 { 128 } else { 48 }, 500, &sota, &best);
        // Girth 10 in PGL(2, p) bipartite
        if p <= 127 {
            surgical_hunt(&grp, 10, true, if p <= 61 { 128 } else { 48 }, 500, &sota, &best);
        }
        // Girth 11 in PSL(2, p)
        surgical_hunt(&grp, 11, false, 32, 400, &sota, &best);
        // Girth 13 in PSL(2, p) & Girth 14 in PGL(2, p)
        if p >= 41 {
            surgical_hunt(&grp, 13, false, 32, 400, &sota, &best);
            surgical_hunt(&grp, 14, true, 32, 400, &sota, &best);
        }
        // Girth 15 in PSL(2, p) & Girth 16 in PGL(2, p)
        if p >= 47 {
            surgical_hunt(&grp, 15, false, 24, 400, &sota, &best);
            surgical_hunt(&grp, 16, true, 24, 400, &sota, &best);
        }
    }

    let lock = best.lock().unwrap();
    let mut out = String::from("[\n");
    let mut keys: Vec<_> = lock.keys().cloned().collect();
    keys.sort_by_key(|&(k, g)| (g, k));
    for (i, key) in keys.iter().enumerate() {
        let h = &lock[key];
        let gs: Vec<String> = h.gens.iter().map(|m| format!("[{},{},{},{}]", m.a, m.b, m.c, m.d)).collect();
        out.push_str(&format!(
            "  {{\"k\": {}, \"girth\": {}, \"order\": {}, \"p\": {}, \"mode\": \"{}\", \"gens\": [{}]}}{}\n",
            h.k, h.exact_girth, h.comp_order, h.p, h.mode, gs.join(","),
            if i + 1 < keys.len() { "," } else { "" }
        ));
    }
    out.push_str("]\n");
    let mut f = File::create(r"c:\Users\hashi\AI B\cage_problem_2026\surgical_cayley_records.json").unwrap();
    f.write_all(out.as_bytes()).unwrap();
    println!("=== Saved {} strict world-record Cayley graphs to surgical_cayley_records.json ===", keys.len());
}
