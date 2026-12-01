module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Relation

/-!
# Flat Co-Eulerian Graphs over `𝔽₂`: Structural Bounds and Odd-Order Non-Existence Below Order 29

A finite simple graph `G` is co-Eulerian (`IsCoEulerian`) if every pair of distinct vertices has an
even number of common neighbours, and flat co-Eulerian (`IsFlatCoEulerian`) if additionally the
`𝔽₂`-valued flatness functional `flatTripleTest G x y c v` is independent of the intermediate
common neighbour `v ∈ N(x) ∩ N(b)` for all edges `x ~ y` and `b ~ c` (equivalently, parallel
transport along two-edge paths `x ~ v ~ b` is path-independent).

This challenge states nine theorems targeting Conjecture 4.7 of Shahn Majid,
*Quantum Riemannian geometries on graphs over `𝔽₂`* (`arXiv:2611.39915v1`, November 2026),
advancing odd-order non-existence for connected flat co-Eulerian graphs from `n < 17` to `n < 29`
via purely structural `𝔽₂`-rank and odd-square local-block proofs:

1. `FlatCoEulerianGraphs.isFlatCoEulerian_iff_transport_const`
2. `FlatCoEulerianGraphs.IsFlatCoEulerian.cubical_covering_dvd_pow`
3. `FlatCoEulerianGraphs.IsFlatCoEulerian.rank_ge_deg_add_localBlockCount_sub_two`
4. `FlatCoEulerianGraphs.all_distTwo_touch_block_even_order`
5. `FlatCoEulerianGraphs.two_block_flat_coeulerian_even_order`
6. `FlatCoEulerianGraphs.odd_order_flat_coeulerian_rank_and_order_bound`
7. `FlatCoEulerianGraphs.odd_order_triangle_free_flat_coeulerian_bound`
8. `FlatCoEulerianGraphs.no_odd_order_flat_coeulerian_lt_twenty_nine`
9. `FlatCoEulerianGraphs.completeGraph_even_flat_coeulerian_witness`
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

open SimpleGraph
open scoped Matrix

section CoreDefinitions

variable {V : Type*}

/-- The finset of common neighbours of `u` and `v` in `G`. -/
abbrev commonNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

/-- The finset of common neighbours of `u`, `v`, and `w` in `G`. -/
abbrev tripleNeighbors (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (u v w : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v ∩ G.neighborFinset w

/-- A finite simple graph is Eulerian if every vertex has even degree. -/
def IsEulerian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∀ u : V, Even (G.neighborFinset u).card

/-- A finite simple graph is co-Eulerian if every pair of distinct vertices has evenly many
common neighbours. -/
def IsCoEulerian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V] : Prop :=
  ∀ u v : V, u ≠ v → Even (commonNeighbors G u v).card

/-- The `𝔽₂`-valued flatness test functional appearing in the composition of parallel transport
across two consecutive edges `x ~ v ~ b`, evaluated at `y ∈ N(x)` and `c ∈ N(b)`. -/
def flatTripleTest (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x y c v : V) : ZMod 2 :=
  (if v = y then 1 else 0) +
    (if v = c then 0 else 1) *
      (((tripleNeighbors G v y c).card : ZMod 2) + (if G.Adj x c then 1 else 0))

/-- A finite simple graph is flat co-Eulerian if it is co-Eulerian and `flatTripleTest G x y c v`
is independent of the intermediate common neighbour `v ∈ N(x) ∩ N(b)` for all edges `x ~ y` and
`b ~ c`. -/
def IsFlatCoEulerian (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V] :
    Prop :=
  IsCoEulerian G ∧
    ∀ x y b c : V, G.Adj x y → G.Adj b c →
      ∀ v w : V, v ∈ commonNeighbors G x b → w ∈ commonNeighbors G x b →
        flatTripleTest G x y c v = flatTripleTest G x y c w

/-- The adjacency matrix of `G` over `ZMod 2`. -/
def adjMatrixZ2 (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V (ZMod 2) :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- The `𝔽₂`-column space of the adjacency matrix of `G`. -/
abbrev colSpace (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Submodule (ZMod 2) (V → ZMod 2) :=
  LinearMap.range (adjMatrixZ2 G).mulVecLin

/-- Entry `(z, y)` of the parallel transport matrix `P_{x, v}` from `N(x)` to `N(v)`. -/
def transportEntry (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (x v y z : V) :
    ZMod 2 :=
  (if v = y then 1 else 0) + (if x = z then 0 else 1) * (if G.Adj y z then 1 else 0)

/-- The parallel transport matrix `P_{x, v}` from `N(x)` to `N(v)` over `ZMod 2`. -/
def transportMatrix (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x v : V) : Matrix (G.neighborFinset v) (G.neighborFinset x) (ZMod 2) :=
  Matrix.of fun z y => transportEntry G x v y.1 z.1

/-- One step of the symmetric bipartite adjacency between the neighbour sets `N(x)` and `N(w)`. -/
def bipartiteStep (G : SimpleGraph V) (x w : V)
    (p q : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}) : Prop :=
  match p, q with
  | Sum.inl u, Sum.inr z => G.Adj u.1 z.1
  | Sum.inr z, Sum.inl u => G.Adj u.1 z.1
  | _, _ => False

/-- The left (`N(x)`) projection of the bipartite connected component containing `p`. -/
noncomputable def bipartiteLeftComponent (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (x w : V) (p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}) : Finset V :=
  letI := Classical.propDecidable
  (G.neighborFinset x).filter fun u =>
    ∃ hu : G.Adj x u, Relation.ReflTransGen (bipartiteStep G x w) p (Sum.inl ⟨u, hu⟩)

end CoreDefinitions

section LocalBlockDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The canonical local block of a neighbour `u ∈ N(x)` under the bipartite step relation
`bipartiteStep G x x` (and `∅` for `u ∉ N(x)`). -/
noncomputable def localBlock (G : SimpleGraph V) [DecidableRel G.Adj] (x u : V) : Finset V :=
  if hu : G.Adj x u then
    bipartiteLeftComponent G x x (Sum.inl ⟨u, hu⟩)
  else
    ∅

/-- The canonical partition of `N(x)` into local blocks. -/
noncomputable def localBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Finset (Finset V) :=
  (G.neighborFinset x).image (localBlock G x)

/-- The number of canonical local blocks in `N(x)`. -/
noncomputable def localBlockCount (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℕ :=
  (localBlocks G x).card

/-- The set of vertices at distance two from `x` (distinct from `x`, nonadjacent to `x`, and
sharing at least one common neighbour with `x`). -/
def distTwo (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ x ∧ ¬ G.Adj x w ∧ (commonNeighbors G x w).Nonempty)

end LocalBlockDefinitions

section ParallelTransportEquivalence

variable {V : Type*}

/-- Equivalence between `IsFlatCoEulerian` and path-independence of two-step parallel transport
`P_{v, b} * P_{x, v}` across intermediate common neighbours `v ∈ N(x) ∩ N(b)`. -/
theorem isFlatCoEulerian_iff_transport_const [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFlatCoEulerian G ↔
      IsCoEulerian G ∧
        ∀ x b v w : V, v ∈ commonNeighbors G x b → w ∈ commonNeighbors G x b →
          transportMatrix G v b * transportMatrix G x v =
            transportMatrix G w b * transportMatrix G x w := by
  sorry

end ParallelTransportEquivalence

section HeadlineTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Majid's cubical covering theorem (Proposition 4.5 of `arXiv:2611.39915v1`): if a connected
`r`-regular flat co-Eulerian graph has all distinct-vertex codegrees at most two, then its vertex
count divides `2 ^ r`. -/
theorem IsFlatCoEulerian.cubical_covering_dvd_pow
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (_hr : 1 ≤ r)
    (hcodeg : ∀ u v : V, u ≠ v → (commonNeighbors G u v).card ≤ 2) :
    Fintype.card V ∣ 2 ^ r := by
  sorry

/-- Rank-Nullity Lower Bound: in a connected Eulerian `r`-regular flat co-Eulerian graph with
`1 ≤ r`, the `𝔽₂`-rank of the adjacency matrix is at least `r + localBlockCount G x - 2`. -/
theorem IsFlatCoEulerian.rank_ge_deg_add_localBlockCount_sub_two
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (hr : 1 ≤ r) (x : V) :
    r + localBlockCount G x - 2 ≤ Module.finrank (ZMod 2) (colSpace G) := by
  sorry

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
    Even (Fintype.card V) := by
  sorry

/-- Universal Two-Block Even-Order Theorem: if a connected Eulerian flat co-Eulerian graph has a
vertex with exactly two canonical local blocks, then the graph has even order. -/
theorem two_block_flat_coeulerian_even_order
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} (htwo : localBlockCount G x = 2) :
    Even (Fintype.card V) := by
  sorry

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
  sorry

/-- If a connected odd-order `r`-regular flat co-Eulerian graph of order at least three is
locally triangle-free at some vertex `x`, then `4 * r - 3 ≤ |V|` and `29 ≤ |V|`. -/
theorem odd_order_triangle_free_flat_coeulerian_bound
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V)
    {r : ℕ} (hreg : G.IsRegularOfDegree r) {x : V}
    (htf : ∀ u ∈ G.neighborFinset x, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) :
    4 * r - 3 ≤ Fintype.card V ∧ 29 ≤ Fintype.card V := by
  sorry

/-- Main Non-Existence Theorem: every connected odd-order flat co-Eulerian graph on at least three
vertices has at least `29` vertices. -/
theorem no_odd_order_flat_coeulerian_lt_twenty_nine
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V) :
    29 ≤ Fintype.card V := by
  sorry

/-- Non-vacuity witness: every complete graph `K_{2m}` with `m ≥ 1` is connected and flat
co-Eulerian. -/
theorem completeGraph_even_flat_coeulerian_witness (m : ℕ) (hm : 1 ≤ m) :
    (⊤ : SimpleGraph (Fin (2 * m))).Connected ∧
    IsFlatCoEulerian (⊤ : SimpleGraph (Fin (2 * m))) := by
  sorry

end HeadlineTheorems

end FlatCoEulerianGraphs
