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
# Shared Core Definitions for Flat Co-Eulerian Graphs over `𝔽₂`

Core definitions for Eulerian, co-Eulerian, and flat co-Eulerian finite simple graphs over `𝔽₂`,
the `𝔽₂`-adjacency matrix and its column space, parallel transport matrices `P_{x, v}`,
canonical local blocks, and distance-two neighbourhoods. Kept with minimal imports and
byte-identical declarations matching `Challenge.lean`.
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

end FlatCoEulerianGraphs
