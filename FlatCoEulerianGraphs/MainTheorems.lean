module

public import FlatCoEulerianGraphs.Defs
public import FlatCoEulerianGraphs.Structure
public import FlatCoEulerianGraphs.BipartiteBlocks
public import FlatCoEulerianGraphs.RankBounds
public import FlatCoEulerianGraphs.DegreeEight

/-!
# Main Structural and Non-Existence Theorems for Flat Co-Eulerian Graphs over `𝔽₂`

This module collects the headline results on flat co-Eulerian finite simple graphs over `𝔽₂`,
studying Conjecture 4.7 of Shahn Majid, *Quantum Riemannian geometries on graphs over `𝔽₂`*
(`arXiv:2611.39915v1`):

* `all_distTwo_touch_block_even_order` and `two_block_flat_coeulerian_even_order`: the unified
  all-touching block theorem and Universal Two-Block Even-Order Theorem.
* `odd_order_flat_coeulerian_rank_and_order_bound`: degree, divisibility, local-block, `𝔽₂`-rank,
  and vertex-order lower bounds (`8 ≤ r`, `4 ∣ r`, `4 ≤ localBlockCount G x`,
  `r + 2 ≤ finrank (colSpace G)`, `2 * r + 5 ≤ |V|`) for connected odd-order flat co-Eulerian
  graphs of order at least three.
* `odd_order_triangle_free_flat_coeulerian_bound`: sharpened bounds `4 * r - 3 ≤ |V|` and
  `29 ≤ |V|` when some vertex has an independent neighbourhood.
* `no_odd_order_flat_coeulerian_lt_twenty_nine`: every connected odd-order flat co-Eulerian graph
  of order at least three has at least `29` vertices (advancing the known bound from `17` to `29`).
* `completeGraph_even_flat_coeulerian_witness`: non-vacuity witness showing that every even
  complete graph `K_{2m}` (`m ≥ 1`) is connected and flat co-Eulerian.
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

open SimpleGraph

section HeadlineTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unified All-Touching Block Theorem: if every distance-two vertex from `x` in a connected
Eulerian flat co-Eulerian graph has a neighbour in a single canonical local block `P` of `x`, then
every non-neighbour `z ≠ x` lies at distance two from `x`, `distTwo G x` has odd size, and the
graph has even order. -/
theorem all_distTwo_touch_block_even_order
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} {P : Finset V} (hP : P ∈ localBlocks G x)
    (htouch : ∀ w ∈ distTwo G x, (P.filter (G.Adj w)).Nonempty) :
    (∀ z : V, z ≠ x → ¬ G.Adj x z → z ∈ distTwo G x) ∧
    Odd (distTwo G x).card ∧
    Even (Fintype.card V) :=
  hflat.even_card_of_all_distTwo_touch_block hconn heul hP htouch

/-- Universal Two-Block Even-Order Theorem: if a connected Eulerian flat co-Eulerian graph has a
vertex with exactly two canonical local blocks, then the graph has even order. -/
theorem two_block_flat_coeulerian_even_order
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} (htwo : localBlockCount G x = 2) :
    Even (Fintype.card V) :=
  hflat.even_card_of_two_localBlocks hconn heul htwo

/-- General structural lower bounds for any connected odd-order `r`-regular flat co-Eulerian graph
of order at least three: `8 ≤ r`, `4 ∣ r`, at least four canonical local blocks at every vertex,
`r + 2 ≤ rank(A)`, and `2 * r + 5 ≤ |V|`. -/
theorem odd_order_flat_coeulerian_rank_and_order_bound
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (x : V) :
    8 ≤ r ∧
    4 ∣ r ∧
    4 ≤ localBlockCount G x ∧
    r + 2 ≤ Module.finrank (ZMod 2) (colSpace G) ∧
    2 * r + 5 ≤ Fintype.card V := by
  have hr_ge : 8 ≤ r := hflat.odd_order_deg_ge_eight hconn hodd hcard hreg
  have hfour_dvd : 4 ∣ r := (hflat.odd_order_eulerian_and_four_dvd hconn hodd hcard hreg).2.2.1
  have hfour_blk : 4 ≤ localBlockCount G x :=
    hflat.four_le_localBlockCount_of_odd_card hconn hodd hcard x
  obtain ⟨hrank, horder⟩ := hflat.odd_order_rank_ge_deg_add_two hconn hodd hcard hreg
  exact ⟨hr_ge, hfour_dvd, hfour_blk, hrank, horder⟩

/-- If a connected odd-order `r`-regular flat co-Eulerian graph of order at least three is
locally triangle-free at some vertex `x`, then `4 * r - 3 ≤ |V|` and `29 ≤ |V|`. -/
theorem odd_order_triangle_free_flat_coeulerian_bound
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {x : V}
    (htf : ∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) :
    4 * r - 3 ≤ Fintype.card V ∧ 29 ≤ Fintype.card V := by
  obtain ⟨_, _, hlin, hge⟩ := hflat.odd_order_triangleFree_bound hconn hodd hcard hreg htf
  exact ⟨hlin, hge⟩

/-- Main Non-Existence Theorem: every connected odd-order flat co-Eulerian graph on at least three
vertices has at least `29` vertices. -/
theorem no_odd_order_flat_coeulerian_lt_twenty_nine
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V) :
    29 ≤ Fintype.card V := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hreg, _⟩ := hflat.exists_regular_degree hconn (by omega)
  have hr_ge : 8 ≤ r := hflat.odd_order_deg_ge_eight hconn hodd hcard hreg
  have hfour_dvd : 4 ∣ r := (hflat.odd_order_eulerian_and_four_dvd hconn hodd hcard hreg).2.2.1
  have horder : 2 * r + 5 ≤ Fintype.card V :=
    (hflat.odd_order_rank_ge_deg_add_two hconn hodd hcard hreg).2
  have hr_eq : r = 8 := by
    rcases hfour_dvd with ⟨k, hk⟩
    omega
  subst hr_eq
  exact degreeEight_no_odd_order_lt_twenty_nine hconn hflat hodd hcard hlt hreg

/-- Non-vacuity witness: every complete graph `K_{2m}` with `m ≥ 1` is connected and flat
co-Eulerian. -/
theorem completeGraph_even_flat_coeulerian_witness (m : ℕ) (hm : 1 ≤ m) :
    (⊤ : SimpleGraph (Fin (2 * m))).Connected ∧
    IsFlatCoEulerian (⊤ : SimpleGraph (Fin (2 * m))) := by
  refine ⟨?_, ?_⟩
  · refine { preconnected := ?_, nonempty := ⟨⟨0, by omega⟩⟩ }
    intro u v
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable huv
  · refine completeGraph_even_isFlatCoEulerian ?_
    rw [Fintype.card_fin]
    exact ⟨m, by omega⟩

end HeadlineTheorems

end FlatCoEulerianGraphs
