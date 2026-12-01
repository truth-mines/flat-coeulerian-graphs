# Flat co-Eulerian graphs over F2 (Lean 4)

This repository contains a standalone Lean 4.35.0 formalization of structural theorems and odd-order non-existence bounds for flat co-Eulerian finite simple graphs over `𝔽₂`. It targets Conjecture 4.7 of Shahn Majid, *Quantum Riemannian geometries on graphs over `𝔽₂`* ([`arXiv:2611.39915v1`](https://arxiv.org/abs/2611.39915v1), November 2026), advancing verified odd-order non-existence from `n < 17` to `n < 29` by purely structural arguments with no computer search.

## Main statements

A finite simple graph `G` is Eulerian (`IsEulerian G`) if every vertex has even degree, and co-Eulerian (`IsCoEulerian G`) if every pair of distinct vertices has an even number of common neighbours. For adjacent vertices `x ~ y` and `b ~ c` and an intermediate common neighbour `v ∈ N(x) ∩ N(b)`, define the `𝔽₂`-valued functional `flatTripleTest G x y c v` as

```text
delta(v, y) + (1 - delta(v, c)) * (|N(v) ∩ N(y) ∩ N(c)| mod 2 + A(x, c))  (mod 2),
```

where `A(x, c) = 1` if `x ~ c` and `0` otherwise. A graph `G` is flat co-Eulerian (`IsFlatCoEulerian G`) if it is co-Eulerian and `flatTripleTest G x y c v = flatTripleTest G x y c w` for all edges `x ~ y` and `b ~ c` and all `v, w ∈ N(x) ∩ N(b)`. Equivalently (`isFlatCoEulerian_iff_transport_const`), parallel transport `P_{x, v}` (`transportMatrix G x v`) along two-edge paths `x ~ v ~ b` is independent of the intermediate vertex `v`.

In Section 4 of `arXiv:2611.39915v1`, Theorem 4.1 and Lemma 4.2 reduce Conjecture 4.7 (that a connected graph of odd order `n > 3` admits a flat quantum Levi-Civita connection over `𝔽₂` if and only if it is the cycle `C_n`) to excluding connected odd-order flat co-Eulerian graphs. Because every connected simple graph on `3` vertices fails to be co-Eulerian, the graph-theoretic formulation excludes all odd orders `n ≥ 3`. Majid established regularity and divisibility constraints (Proposition 4.4), a cubical covering divisibility theorem (Proposition 4.5), and verified non-existence for `n < 17`.

The nine compared theorems in `comparator.json` are:

1. `FlatCoEulerianGraphs.isFlatCoEulerian_iff_transport_const`. Equivalence between `IsFlatCoEulerian G` and path-independence of two-step parallel transport matrices `P_{v, b} * P_{x, v} = P_{w, b} * P_{x, w}` across `v, w ∈ N(x) ∩ N(b)` (Majid Lemma 4.2).
2. `FlatCoEulerianGraphs.IsFlatCoEulerian.cubical_covering_dvd_pow`. Majid Proposition 4.5: if a connected `r`-regular flat co-Eulerian graph (`1 ≤ r`) has all distinct-vertex codegrees at most `2`, then `|V|` divides `2 ^ r`.
3. `FlatCoEulerianGraphs.IsFlatCoEulerian.rank_ge_deg_add_localBlockCount_sub_two`. Local-block `𝔽₂`-rank lower bound: in any connected Eulerian `r`-regular flat co-Eulerian graph (`1 ≤ r`), `r + localBlockCount G x - 2 ≤ Module.finrank (ZMod 2) (colSpace G)`.
4. `FlatCoEulerianGraphs.all_distTwo_touch_block_even_order`. Unified All-Touching Block Theorem: if every vertex in `distTwo G x` touches one canonical local block `P ∈ localBlocks G x` in a connected Eulerian flat co-Eulerian graph, then every non-neighbour `z ≠ x` lies at distance two from `x`, `|distTwo G x|` is odd, and `|V|` is even.
5. `FlatCoEulerianGraphs.two_block_flat_coeulerian_even_order`. Universal Two-Block Even-Order Theorem: if a connected Eulerian flat co-Eulerian graph has a vertex with `localBlockCount G x = 2`, then `|V|` is even.
6. `FlatCoEulerianGraphs.odd_order_flat_coeulerian_rank_and_order_bound`. Every connected odd-order `r`-regular flat co-Eulerian graph on `|V| ≥ 3` vertices satisfies `8 ≤ r`, `4 ∣ r`, `4 ≤ localBlockCount G x`, `r + 2 ≤ Module.finrank (ZMod 2) (colSpace G)`, and `2 * r + 5 ≤ |V|`.
7. `FlatCoEulerianGraphs.odd_order_triangle_free_flat_coeulerian_bound`. If a connected odd-order `r`-regular flat co-Eulerian graph on `|V| ≥ 3` vertices has an independent (locally triangle-free) neighbourhood at some vertex `x`, then `4 * r - 3 ≤ |V|` and `29 ≤ |V|`.
8. `FlatCoEulerianGraphs.no_odd_order_flat_coeulerian_lt_twenty_nine`. Main Non-Existence Theorem: every connected odd-order flat co-Eulerian graph on at least `3` vertices has at least `29` vertices.
9. `FlatCoEulerianGraphs.completeGraph_even_flat_coeulerian_witness`. Non-vacuity witness: every even complete graph `K_{2m}` (`m ≥ 1`) is connected and flat co-Eulerian.

### Scope and remaining open problems

The threshold `n = 29` is the first odd order admissible under the general rank bounds, both at degree `r = 12` (via `2 * r + 5 = 29`) and at locally triangle-free degree `r = 8` (via `4 * r - 3 = 29`). Full Conjecture 4.7 for connected odd-order flat co-Eulerian graphs of order `n ≥ 29` (in particular, the smallest remaining open degree `r = 8`) remains open.

## Repository layout

- `Challenge.lean`. Minimal Mathlib-only statement module defining `commonNeighbors`, `tripleNeighbors`, `IsEulerian`, `IsCoEulerian`, `flatTripleTest`, `IsFlatCoEulerian`, `adjMatrixZ2`, `colSpace`, `transportEntry`, `transportMatrix`, `bipartiteStep`, `bipartiteLeftComponent`, `localBlock`, `localBlocks`, `localBlockCount`, `distTwo`, and the nine compared theorems with `sorry`.
- `Solution.lean`. Imports `FlatCoEulerianGraphs` and supplies sorry-free proofs using only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `FlatCoEulerianGraphs.lean`. Root library module re-exporting all eight submodules.
- `FlatCoEulerianGraphs/ChallengeDefs.lean`. Shared core definitions kept byte-identical to `Challenge.lean` with identical minimal imports.
- `FlatCoEulerianGraphs/Defs.lean`. `ZMod 2` helpers, `adjMatrixZ2` symmetry and nilpotence (`adjMatrixZ2_sq_eq_zero`), parallel transport matrix transpose and composition (`transport_mul_apply`, `isFlatCoEulerian_iff_transport_const`, `transport_return_eq_one`), and the even complete-graph witness (`completeGraph_even_isFlatCoEulerian`).
- `FlatCoEulerianGraphs/LocalModels.lean`. Self-contained finite classifications of odd-square components of orders `3` (`K_3`) and `5` (`K_5` or bowtie), `3 × 3` odd-square bipartite graphs (`C_6` halves), `𝔽₂⁵` orthonormal bases and the weight-sum bound `≤ 31` (`f2_five_orthonormal_edge_sum_le_thirty_one`), the bowtie triple-subset cardinality bound `≤ 4` (`bowtie_triple_subset_card_le_four`), and the disjoint-triangle obstruction (`no_two_disjoint_triangles_of_independent_and_nonedge`).
- `FlatCoEulerianGraphs/Structure.lean`. Majid Proposition 4.4 (regularity, odd triple-neighbours, distinct neighbourhoods, odd order implies Eulerian and `4 ∣ r`), `𝔽₂`-rank parity and square-zero rank bound (`adjMatrixZ2_even_rank`, `adjMatrixZ2_two_mul_rank_le`), Majid Proposition 4.5 (`cubical_covering_dvd_pow`), and the degree lower bound `odd_order_deg_ge_eight`.
- `FlatCoEulerianGraphs/BipartiteBlocks.lean`. Odd-square bipartite components (`bipartiteComponent_odd_square`), the four-line block parity theorem (`oddSquareBlock_subset_zero_or_odd`), canonical local block partitions and trichotomy (`localBlocks_trichotomy`), the unified all-touching block theorem (`even_card_of_all_distTwo_touch_block`), the universal two-block even-order theorem (`even_card_of_two_localBlocks`), and `four_le_localBlockCount_of_odd_card`.
- `FlatCoEulerianGraphs/RankBounds.lean`. Neighbour-column linear independence (`nbrCol_linear_relation_const`), non-neighbour column exclusion (`colVec_not_mem_nbrSpan_of_not_adj`), block-sum vectors, the rank-nullity lower bound (`rank_ge_deg_add_localBlockCount_sub_two`), diameter-two tightness at equality (`distTwo_of_rank_eq_deg_add_localBlockCount_sub_two`), and global odd-order bounds (`odd_order_rank_ge_deg_add_two`, `odd_order_triangleFree_bound`).
- `FlatCoEulerianGraphs/DegreeEight.lean`. Elimination of all odd-order `8`-regular local block profiles below `29` vertices (`six` blocks, `{3, 3, 1, 1}`, and `{5, 1, 1, 1}` for both `K_5` and bowtie models) proving `degreeEight_no_odd_order_lt_twenty_nine`.
- `FlatCoEulerianGraphs/MainTheorems.lean`. Public headline theorems and the even complete-graph witness.
- `PROOF.md`. Self-contained mathematical write-up with a complete cross-reference table mapping every lemma and theorem to its Lean declaration.
- `comparator.json`, `formalization.yaml`, `.zenodo.json`, `.github/workflows/palomar-preflight.yml`. Palomar Comparator configuration, v0.4 formalization metadata, Zenodo metadata, and Palomar mechanical preflight CI workflow.

## Verification

Requires Lean `v4.35.0` (pinned in `lean-toolchain`) and Mathlib `v4.35.0` (pinned in `lake-manifest.json`).

```bash
lake build Challenge Solution
lake comparator --config comparator.json
```

All nine compared theorems compile without `sorry` or compiler warnings in `Solution` and depend only on the standard Lean axioms `propext`, `Quot.sound`, and `Classical.choice`.

## Reference and disclosure

- Shahn Majid, *Quantum Riemannian geometries on graphs over `𝔽₂`*, [`arXiv:2611.39915v1`](https://arxiv.org/abs/2611.39915v1) (November 2026).

The proof and Lean formalization were developed with automated assistance under human supervision and audited against `arXiv:2611.39915v1`; no independent human peer review has been performed yet.

## License

MIT. See [LICENSE](LICENSE).
