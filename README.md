# `cage-problem-lean4`

**Lean 4 Formalization of Bilateral Good Structures, Bipartite Splicing Cascades, Metabelian Obstructions, and Pure-Kernel Cage Upper-Bound Certificates**

Author: **Katsutoshi Hashimoto** (Independent Researcher, Kyoto, Japan; ORCID: [`0009-0009-8292-5085`](https://orcid.org/0009-0009-8292-5085))  
Software Archive DOI: [`10.5281/zenodo.24858332`](https://doi.org/10.5281/zenodo.24858332) | Preprint DOI: [`10.5281/zenodo.24858352`](https://doi.org/10.5281/zenodo.24858352)

---

## Overview

This repository provides the Lean 4 (`leanprover/lean4:v4.35.0` + `Mathlib v4.35.0`) formalization and standalone verification artifacts accompanying the paper:

> *Bilateral Good Substructures in Generalized Hexagons, Metabelian Girth Obstructions, and Improved Upper Bounds for the Cage Problem* (December 2026).

### Formalized Modules (`CageProblem/`)

1. **`CageProblem/Basic.lean`** — Formal statements of `IsRegularOfGirth`, `CageLowerBound`, and `CageUpperBound` (matching `LeapsInBounds.Cage` over `Mathlib.Combinatorics.SimpleGraph.Girth`), together with regular bipartite incidence systems `RegularBipartiteIncidence`.
2. **`CageProblem/BilateralGood.lean`** — **Theorem 1 (Bilateral $(s, 0) + (0, s)$ Good-Structure Superposition)**, two-character $\{s, r\}$ criteria, double-counting balance $|\mathcal{P}_0| = |\mathcal{L}_0|$, girth preservation of excised Levi graphs, and exact polynomial order identities for **Theorem 2** ($2(q^5 - 3q^3 - q^2)$) and **Theorem 3** ($2(q^5 - 5q^3 + 11q)$ in characteristic $3$).
3. **`CageProblem/BipartiteCascade.lean`** — Constructive even-degree vertex-matching splicing (`vertexSpliceGraph_regular`) and all-degree bipartite edge-bijection splicing (`bipartiteEdgeSpliceGraph_regular_and_bipartite`), preserving exact degree $k$ and 2-colorability.
4. **`CageProblem/AffineObstruction.lean`** — **Sharp Universal Girth-14 Metabelian & $\mathrm{AGL}(1, R)$ Obstruction** (`metabelian_length7_collision` and `affine1D_length7_collision` over any `CommRing R`).
5. **`CageProblem/KernelVerifier.lean`** — Pure-kernel pull-based boolean exact-girth and regularity certifier (`checkRegularGirth_sound`), using zero `Lean.ofReduceBool` (`native_decide`) and zero `sorry`.
6. **`CageProblem/Certificates.lean`** — 14 pure-kernel `by rfl` cage upper-bound theorems (`n = 10` to `n = 62`), certifying 11 classical exact cages (`(3,5)=10`, `(3,6)=14`, `(3,7)=24`, `(3,8)=30`, `(4,5)=19`, `(4,6)=26`, `(5,5)=30`, `(5,6)=42`, `(6,5)=40`, `(6,6)=62`, `(7,5)=50`) together with explicit instances of all three splicing branches (`pg23_vertex_spliced_4_5_25`, `tutte_odd_spliced_3_7_28`, and `tutte_edge_spliced_3_6_28`), giving **37 audited Lean 4 declarations** across 6 modules.

### Verified World-Record Upper Bounds (`verified_records_master.json`)

`verified_records_master.json` contains all **34 strict upper-bound improvements** over December 2026 state-of-the-art tables (`Leaps in Bounds`, *House of Graphs*, Exoo–Jajcay *Dynamic Survey DS16*, Bamberg–Bishnoi–Royle 2018, Lazebnik–Ustimenko–Woldar 1997, Exoo et al. 2026, and November 2026 records):
- **Girth 10** ($k = 7, \dots, 20$): 14 improvements (including `n(7, 10) <= 24,360` via bipartite $\mathrm{PGL}(2, 29)$ and $k = 8 \dots 20$ up to $2.91\times$ smaller).
- **Girth 11** ($k = 7, 11, \dots, 20$): 11 improvements (up to $49.42\times$ smaller; $-252{,}226{,}401$ vertices at $(20, 11)$).
- **Girth 12** ($k = 7, 11, 13, 16, 19$): 5 improvements via hyperbolic-hyperplane bilateral $1$-good excision $H_1(q)$ ($2(q^5 - 3q^3 - q^2)$).
- **Girths 13–16**: `n(5, 13) <= 285,852` ($\mathrm{PSL}(2, 83)$), `n(5, 14) <= 388,944` (bipartite $\mathrm{PGL}(2, 73)$), `n(4, 15) <= 51,888` ($\mathrm{PSL}(2, 47)$, $60.23\times$ smaller), and `n(4, 16) <= 103,776` (bipartite $\mathrm{PGL}(2, 47)$, $30.11\times$ smaller).

---

## Reproducing Formal & Computational Verification

```bash
# 1. Build all Lean 4 modules (0 sorry, 0 native_decide, 0 warnings)
lake build

# 2. Verify every declaration depends only on [propext, Classical.choice, Quot.sound]
lake env lean scripts/verify_axioms.lean

# 3. Verify explicit algebraic constructions and Cayley witnesses in Python
python scripts/verify_all_records.py
```

## License

MIT License (see [`LICENSE`](LICENSE)).
