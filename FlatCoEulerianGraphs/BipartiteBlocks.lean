module

public import FlatCoEulerianGraphs.Defs
public import FlatCoEulerianGraphs.Structure
public import FlatCoEulerianGraphs.LocalModels
public import Mathlib.Logic.Relation

/-!
# Bipartite Components and Canonical Local Block Partitions

This module develops the bipartite-component and local-block structure of flat co-Eulerian graphs
over `𝔽₂`, studying Conjecture 4.7 of Shahn Majid, *Quantum Riemannian geometries on graphs over
`𝔽₂`* (`arXiv:2611.39915v1`):

* **Nonadjacent bipartite components (`bipartiteStep`, `IsBipartiteComponent`)**:
  `IsFlatCoEulerian.bipartiteComponent_odd_square` shows that every connected bipartite component
  between `N(x)` and `N(w)` for nonadjacent vertices `x, w` has positive even degrees, odd pairwise
  codegrees on each side, and equal odd side sizes at least three.
  `exists_bipartiteComponent_of_edge` constructs the component of a bipartite edge, and
  `IsFlatCoEulerian.exists_two_disjoint_three_components_of_six_active` splits six active right
  vertices into two disjoint `3 × 3` components.
* **Four-line block parity theorem (`oddSquareBlock_subset_zero_or_odd`)**:
  in any odd-square bipartite incidence system, every column subset whose intersection with each
  row has size zero or odd has total size zero or odd.
* **Canonical local block partition (`localBlock`, `localBlocks`, `localBlockCount`, `distTwo`)**:
  partition properties, odd block sizes (`IsFlatCoEulerian.localBlocks_odd_card`), even block count
  (`IsFlatCoEulerian.even_localBlockCount`), even intersections inside `N(x)`
  (`IsFlatCoEulerian.localBlocks_adj_even_in_nbr`), zero-or-odd intersections with non-neighbours
  (`IsFlatCoEulerian.localBlocks_touch_zero_or_odd`), the singleton / non-bipartite / bipartite-half
  trichotomy (`IsFlatCoEulerian.localBlocks_trichotomy`), the unified all-touching block theorem
  (`IsFlatCoEulerian.even_card_of_all_distTwo_touch_block`), the universal two-block even-order
  theorem (`IsFlatCoEulerian.even_card_of_two_localBlocks`), and the four-block lower bound for
  odd-order graphs (`IsFlatCoEulerian.four_le_localBlockCount_of_odd_card`).
-/

set_option autoImplicit false

@[expose] public section

namespace FlatCoEulerianGraphs

open SimpleGraph
open scoped Matrix

section AuxHelpers

private lemma not_odd_of_even_nat {n : ℕ} (he : Even n) (ho : Odd n) : False := by
  rcases he with ⟨a, ha⟩
  rcases ho with ⟨b, hb⟩
  omega

private lemma card_univ_filter_coe {V : Type*} [DecidableEq V]
    (S : Finset V) (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x : S => p x.1)).card = (S.filter p).card := by
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvS, hpv⟩
    exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩, rfl⟩

private lemma nonempty_univ_filter_coe_iff {V : Type*} [DecidableEq V]
    (S : Finset V) (p : V → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x : S => p x.1)).Nonempty ↔ (S.filter p).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos, card_univ_filter_coe]

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

end AuxHelpers

section BipartiteComponents

variable {V : Type*}

lemma bipartiteStep_symm (G : SimpleGraph V) (x w : V)
    {p q : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}}
    (h : bipartiteStep G x w p q) :
    bipartiteStep G x w q p := by
  cases p <;> cases q <;> exact h

lemma bipartiteReach_symm (G : SimpleGraph V) (x w : V)
    {p q : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}}
    (h : Relation.ReflTransGen (bipartiteStep G x w) p q) :
    Relation.ReflTransGen (bipartiteStep G x w) q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.head (bipartiteStep_symm G x w hstep) ih

private lemma bipartiteStep_swap (G : SimpleGraph V) (x w : V)
    {p q : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}}
    (h : bipartiteStep G x w p q) :
    bipartiteStep G w x p.swap q.swap := by
  cases p <;> cases q <;> simp only [bipartiteStep, Sum.swap] at h ⊢
  · exact h.symm
  · exact h.symm

private lemma bipartiteReach_swap (G : SimpleGraph V) (x w : V)
    {p q : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}}
    (h : Relation.ReflTransGen (bipartiteStep G x w) p q) :
    Relation.ReflTransGen (bipartiteStep G w x) p.swap q.swap := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih (bipartiteStep_swap G x w hstep)

private lemma bipartiteReach_left_invariant (G : SimpleGraph V) (x w : V)
    (Q : {u : V // G.Adj x u} → Prop)
    (hstep : ∀ u v : {u : V // G.Adj x u}, ∀ z : {z : V // G.Adj w z},
      G.Adj u.1 z.1 → G.Adj v.1 z.1 → Q u → Q v)
    {u v : {u : V // G.Adj x u}}
    (hreach : Relation.ReflTransGen (bipartiteStep G x w) (Sum.inl u) (Sum.inl v))
    (hu : Q u) :
    Q v := by
  let lift : Sum {u : V // G.Adj x u} {z : V // G.Adj w z} → Prop
    | Sum.inl a => Q a
    | Sum.inr z => ∃ a : {u : V // G.Adj x u}, G.Adj a.1 z.1 ∧ Q a
  have hpres : ∀ {p q}, bipartiteStep G x w p q → lift p → lift q := by
    intro p q hpq hp
    cases p with
    | inl a =>
      cases q with
      | inl _ => exact hpq.elim
      | inr z => exact ⟨a, hpq, hp⟩
    | inr z =>
      cases q with
      | inl b =>
        rcases hp with ⟨a, haz, hQa⟩
        exact hstep a b z haz hpq hQa
      | inr _ => exact hpq.elim
  have hgen : ∀ {q}, Relation.ReflTransGen (bipartiteStep G x w) (Sum.inl u) q → lift q := by
    intro q hq
    induction hq with
    | refl => exact hu
    | tail _ hst ih => exact hpres hst ih
  exact hgen hreach

/-- A nontrivial connected component `(L, R)` of the bipartite adjacency graph between `N(x)` and
`N(w)`. -/
def IsBipartiteComponent (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    (x w : V) (L R : Finset V) : Prop :=
  L ⊆ G.neighborFinset x ∧
  R ⊆ G.neighborFinset w ∧
  L.Nonempty ∧
  R.Nonempty ∧
  (∀ y ∈ L, ∀ z ∈ G.neighborFinset w, G.Adj y z → z ∈ R) ∧
  (∀ z ∈ R, ∀ y ∈ G.neighborFinset x, G.Adj y z → y ∈ L) ∧
  (∀ u z : V, ∀ (hu : G.Adj x u) (hz : G.Adj w z), u ∈ L → z ∈ R →
    Relation.ReflTransGen (bipartiteStep G x w) (Sum.inl ⟨u, hu⟩) (Sum.inr ⟨z, hz⟩))

lemma IsBipartiteComponent.symm [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V} {L R : Finset V}
    (hcomp : IsBipartiteComponent G x w L R) :
    IsBipartiteComponent G w x R L := by
  rcases hcomp with ⟨hLsub, hRsub, hLne, hRne, hLR, hRL, hconn⟩
  refine ⟨hRsub, hLsub, hRne, hLne, ?_, ?_, ?_⟩
  · intro z hz y hy hzy
    exact hRL z hz y hy hzy.symm
  · intro y hy z hz hzy
    exact hLR y hy z hz hzy.symm
  · intro z u hz hu hzR huL
    have hpath := hconn u z hu hz huL hzR
    exact bipartiteReach_symm G w x (bipartiteReach_swap G x w hpath)

private lemma IsBipartiteComponent.left_reach [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V} {L R : Finset V}
    (hcomp : IsBipartiteComponent G x w L R)
    {u y : V} (hu : G.Adj x u) (hy : G.Adj x y) (huL : u ∈ L) (hyL : y ∈ L) :
    Relation.ReflTransGen (bipartiteStep G x w) (Sum.inl ⟨u, hu⟩) (Sum.inl ⟨y, hy⟩) := by
  rcases hcomp.2.2.2.1 with ⟨z, hzR⟩
  have hz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp (hcomp.2.1 hzR)
  exact Relation.ReflTransGen.trans
    (hcomp.2.2.2.2.2.2 u z hu hz huL hzR)
    (bipartiteReach_symm G x w (hcomp.2.2.2.2.2.2 y z hy hz hyL hzR))

private lemma IsBipartiteComponent.mem_of_reach [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V} {L R : Finset V}
    (hcomp : IsBipartiteComponent G x w L R)
    {p q : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}}
    (hreach : Relation.ReflTransGen (bipartiteStep G x w) p q) :
    Sum.elim (fun u : {u : V // G.Adj x u} => u.1 ∈ L)
      (fun z : {z : V // G.Adj w z} => z.1 ∈ R) p →
    Sum.elim (fun u : {u : V // G.Adj x u} => u.1 ∈ L)
      (fun z : {z : V // G.Adj w z} => z.1 ∈ R) q := by
  intro hp
  induction hreach with
  | refl => exact hp
  | @tail b c _ hstep ih =>
      cases b with
      | inl u =>
        cases c with
        | inl _ => exact hstep.elim
        | inr z =>
          exact hcomp.2.2.2.2.1 u.1 ih z.1 ((SimpleGraph.mem_neighborFinset G w z.1).mpr z.2) hstep
      | inr z =>
        cases c with
        | inl u =>
          exact hcomp.2.2.2.2.2.1 z.1 ih u.1 ((SimpleGraph.mem_neighborFinset G x u.1).mpr u.2) hstep
        | inr _ => exact hstep.elim

private lemma IsBipartiteComponent.eq_of_left_mem [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V} {leftA rightA leftB rightB : Finset V}
    (hA : IsBipartiteComponent G x w leftA rightA)
    (hB : IsBipartiteComponent G x w leftB rightB)
    {u : V} (huA : u ∈ leftA) (huB : u ∈ leftB) :
    leftA = leftB ∧ rightA = rightB := by
  have hu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp (hA.1 huA)
  have hsubR : rightA ⊆ rightB := by
    intro z hzA
    have hz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp (hA.2.1 hzA)
    exact hB.mem_of_reach (hA.2.2.2.2.2.2 u z hu hz huA hzA) huB
  have hsubR' : rightB ⊆ rightA := by
    intro z hzB
    have hz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp (hB.2.1 hzB)
    exact hA.mem_of_reach (hB.2.2.2.2.2.2 u z hu hz huB hzB) huA
  have hsubL : leftA ⊆ leftB := by
    intro y hyA
    have hy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp (hA.1 hyA)
    exact hB.mem_of_reach (hA.left_reach hu hy huA hyA) huB
  have hsubL' : leftB ⊆ leftA := by
    intro y hyB
    have hy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp (hB.1 hyB)
    exact hA.mem_of_reach (hB.left_reach hu hy huB hyB) huA
  exact ⟨Finset.Subset.antisymm hsubL hsubL', Finset.Subset.antisymm hsubR hsubR'⟩

private lemma IsBipartiteComponent.eq_or_disjoint [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V} {leftA rightA leftB rightB : Finset V}
    (hA : IsBipartiteComponent G x w leftA rightA)
    (hB : IsBipartiteComponent G x w leftB rightB) :
    (leftA = leftB ∧ rightA = rightB) ∨ (Disjoint leftA leftB ∧ Disjoint rightA rightB) := by
  by_cases hL : Disjoint leftA leftB
  · by_cases hR : Disjoint rightA rightB
    · exact Or.inr ⟨hL, hR⟩
    · rw [Finset.not_disjoint_iff] at hR
      rcases hR with ⟨z, hzA, hzB⟩
      have heq := (hA.symm).eq_of_left_mem hB.symm hzA hzB
      exact Or.inl ⟨heq.2, heq.1⟩
  · rw [Finset.not_disjoint_iff] at hL
    rcases hL with ⟨u, huA, huB⟩
    exact Or.inl (hA.eq_of_left_mem hB huA huB)

/-- The right (`N(w)`) projection of the bipartite connected component containing `p`. -/
noncomputable def bipartiteRightComponent (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (x w : V) (p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}) : Finset V :=
  letI := Classical.propDecidable
  (G.neighborFinset w).filter fun z =>
    ∃ hz : G.Adj w z, Relation.ReflTransGen (bipartiteStep G x w) p (Sum.inr ⟨z, hz⟩)

lemma mem_bipartiteLeftComponent [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V}
    {p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}} {u : V} :
    u ∈ bipartiteLeftComponent G x w p ↔
      ∃ hu : G.Adj x u, Relation.ReflTransGen (bipartiteStep G x w) p (Sum.inl ⟨u, hu⟩) := by
  classical
  simp only [bipartiteLeftComponent, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

lemma mem_bipartiteRightComponent [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V}
    {p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}} {z : V} :
    z ∈ bipartiteRightComponent G x w p ↔
      ∃ hz : G.Adj w z, Relation.ReflTransGen (bipartiteStep G x w) p (Sum.inr ⟨z, hz⟩) := by
  classical
  simp only [bipartiteRightComponent, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

private lemma bipartiteLeftComponent_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x w : V)
    (p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}) :
    bipartiteLeftComponent G x w p ⊆ G.neighborFinset x := by
  intro u hu
  exact (SimpleGraph.mem_neighborFinset G x u).mpr (mem_bipartiteLeftComponent.mp hu).1

private lemma bipartiteRightComponent_subset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x w : V)
    (p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z}) :
    bipartiteRightComponent G x w p ⊆ G.neighborFinset w := by
  intro z hz
  exact (SimpleGraph.mem_neighborFinset G w z).mpr (mem_bipartiteRightComponent.mp hz).1

private lemma isBipartiteComponent_of_components [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w : V}
    (p : Sum {u : V // G.Adj x u} {z : V // G.Adj w z})
    (hLne : (bipartiteLeftComponent G x w p).Nonempty)
    (hRne : (bipartiteRightComponent G x w p).Nonempty) :
    IsBipartiteComponent G x w (bipartiteLeftComponent G x w p)
      (bipartiteRightComponent G x w p) := by
  refine ⟨bipartiteLeftComponent_subset G x w p, bipartiteRightComponent_subset G x w p,
    hLne, hRne, ?_, ?_, ?_⟩
  · intro y hy z hz hyz
    rcases mem_bipartiteLeftComponent.mp hy with ⟨_, hpy⟩
    have hwz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp hz
    exact mem_bipartiteRightComponent.mpr ⟨hwz, Relation.ReflTransGen.tail hpy hyz⟩
  · intro z hz y hy hyz
    rcases mem_bipartiteRightComponent.mp hz with ⟨_, hpz⟩
    have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
    exact mem_bipartiteLeftComponent.mpr ⟨hxy, Relation.ReflTransGen.tail hpz hyz⟩
  · intro u z _ _ huL hzR
    rcases mem_bipartiteLeftComponent.mp huL with ⟨_, hpu⟩
    rcases mem_bipartiteRightComponent.mp hzR with ⟨_, hpz⟩
    exact Relation.ReflTransGen.trans (bipartiteReach_symm G x w hpu) hpz

/-- Every bipartite edge between `N(x)` and `N(w)` lies in a nontrivial bipartite component. -/
theorem exists_bipartiteComponent_of_edge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x w u z : V}
    (_hnadj : ¬ G.Adj x w)
    (hu : u ∈ G.neighborFinset x) (hz : z ∈ G.neighborFinset w) (huz : G.Adj u z) :
    ∃ L R : Finset V, IsBipartiteComponent G x w L R ∧ u ∈ L ∧ z ∈ R := by
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp hu
  have hwz : G.Adj w z := (SimpleGraph.mem_neighborFinset G w z).mp hz
  let seed : Sum {a : V // G.Adj x a} {b : V // G.Adj w b} := Sum.inl ⟨u, hxu⟩
  have huL : u ∈ bipartiteLeftComponent G x w seed :=
    mem_bipartiteLeftComponent.mpr ⟨hxu, Relation.ReflTransGen.refl⟩
  have hzR : z ∈ bipartiteRightComponent G x w seed :=
    mem_bipartiteRightComponent.mpr ⟨hwz, Relation.ReflTransGen.single huz⟩
  exact ⟨bipartiteLeftComponent G x w seed, bipartiteRightComponent G x w seed,
    isBipartiteComponent_of_components seed ⟨u, huL⟩ ⟨z, hzR⟩, huL, hzR⟩

private lemma bipartiteComponent_left_deg [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hnadj : ¬ G.Adj x w)
    {L R : Finset V} (hcomp : IsBipartiteComponent G x w L R) :
    ∀ u ∈ L, (R.filter (G.Adj u)).Nonempty ∧ Even (R.filter (G.Adj u)).card := by
  intro u huL
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp (hcomp.1 huL)
  have huw : u ≠ w := fun h => hnadj (h ▸ hxu)
  have hfilt_eq : R.filter (G.Adj u) = commonNeighbors G u w := by
    ext z
    simp only [Finset.mem_filter, mem_commonNeighbors]
    constructor
    · rintro ⟨hzR, huz⟩
      exact ⟨huz, (SimpleGraph.mem_neighborFinset G w z).mp (hcomp.2.1 hzR)⟩
    · rintro ⟨huz, hwz⟩
      exact ⟨hcomp.2.2.2.2.1 u huL z ((SimpleGraph.mem_neighborFinset G w z).mpr hwz) huz, huz⟩
  refine ⟨?_, ?_⟩
  · rcases hcomp.2.2.2.1 with ⟨zSeed, hzSeedR⟩
    have hwzSeed : G.Adj w zSeed := (SimpleGraph.mem_neighborFinset G w zSeed).mp (hcomp.2.1 hzSeedR)
    have hpath := hcomp.2.2.2.2.2.2 u zSeed hxu hwzSeed huL hzSeedR
    rcases Relation.ReflTransGen.cases_head hpath with hEq | ⟨q, hstep, _⟩
    · exact absurd hEq (by simp)
    · cases q with
      | inl _ => exact hstep.elim
      | inr z =>
        have hzR : z.1 ∈ R :=
          hcomp.2.2.2.2.1 u huL z.1 ((SimpleGraph.mem_neighborFinset G w z.1).mpr z.2) hstep
        exact ⟨z.1, Finset.mem_filter.mpr ⟨hzR, hstep⟩⟩
  · rw [hfilt_eq]
    exact hflat.1 u w huw

private lemma bipartiteComponent_left_codeg [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hnadj : ¬ G.Adj x w)
    {L R : Finset V} (hcomp : IsBipartiteComponent G x w L R) :
    ∀ u ∈ L, ∀ y ∈ L, u ≠ y → Odd (R.filter (fun z => G.Adj u z ∧ G.Adj y z)).card := by
  intro u huL y hyL huy
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp (hcomp.1 huL)
  have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp (hcomp.1 hyL)
  let M : V → ZMod 2 := fun a =>
    (if a = y then 1 else 0) + ((tripleNeighbors G a y w).card : ZMod 2)
  have hM_eq_flat : ∀ a : V, G.Adj x a → flatTripleTest G x y w a = M a := by
    intro a hxa
    have haw : a ≠ w := fun h => hnadj (h ▸ hxa)
    simp only [flatTripleTest, M, haw, hnadj, ↓reduceIte, one_mul, add_zero]
  have hM_step : ∀ a b : {a : V // G.Adj x a}, ∀ z : {z : V // G.Adj w z},
      G.Adj a.1 z.1 → G.Adj b.1 z.1 → M a.1 = M y → M b.1 = M y := by
    intro a b z haz hbz ha_eq
    have htest := hflat.2 x y z.1 w hxy z.2.symm a.1 b.1
      (mem_commonNeighbors.mpr ⟨a.2, haz.symm⟩)
      (mem_commonNeighbors.mpr ⟨b.2, hbz.symm⟩)
    rw [hM_eq_flat a.1 a.2, hM_eq_flat b.1 b.2] at htest
    exact htest.symm.trans ha_eq
  have hreach := hcomp.left_reach hxy hxu hyL huL
  have hMu : M u = M y :=
    bipartiteReach_left_invariant G x w (fun a => M a.1 = M y) hM_step hreach rfl
  have hyw : y ≠ w := fun h => hnadj (h ▸ hxy)
  have hMy : M y = 1 := by
    have htriple : tripleNeighbors G y y w = commonNeighbors G y w := by
      simp [tripleNeighbors, commonNeighbors, Finset.inter_self]
    simp only [M, ↓reduceIte, htriple, (even_iff_natCast_zmod2_eq_zero _).mp (hflat.1 y w hyw),
      add_zero]
  rw [hMy] at hMu
  simp only [M, huy, ↓reduceIte, zero_add] at hMu
  have hfilt_eq : R.filter (fun z => G.Adj u z ∧ G.Adj y z) = tripleNeighbors G u y w := by
    ext z
    simp only [Finset.mem_filter, mem_tripleNeighbors]
    constructor
    · rintro ⟨hzR, huz, hyz⟩
      exact ⟨huz, hyz, (SimpleGraph.mem_neighborFinset G w z).mp (hcomp.2.1 hzR)⟩
    · rintro ⟨huz, hyz, hwz⟩
      exact ⟨hcomp.2.2.2.2.1 u huL z ((SimpleGraph.mem_neighborFinset G w z).mpr hwz) huz, huz, hyz⟩
  rw [hfilt_eq]
  exact (odd_iff_natCast_zmod2_eq_one _).mpr hMu

private lemma bipartiteComponent_left_odd_and_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hnadj : ¬ G.Adj x w)
    {L R : Finset V} (hcomp : IsBipartiteComponent G x w L R) :
    Odd L.card ∧ L.card ≤ R.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hLdeg := bipartiteComponent_left_deg hflat hnadj hcomp
  have hRdeg : ∀ z ∈ R, (L.filter (fun u => G.Adj u z)).Nonempty ∧
      Even (L.filter (fun u => G.Adj u z)).card := by
    intro z hz
    have hsym := bipartiteComponent_left_deg hflat (fun h => hnadj h.symm) hcomp.symm z hz
    have hfeq : L.filter (fun u => G.Adj u z) = L.filter (G.Adj z) := by
      ext u; simp [G.adj_comm]
    rwa [hfeq]
  have hLcodeg := bipartiteComponent_left_codeg hflat hnadj hcomp
  let C : Matrix L R (ZMod 2) := Matrix.of fun u z => if G.Adj u.1 z.1 then 1 else 0
  let onesL : L → ZMod 2 := fun _ => 1
  let onesR : R → ZMod 2 := fun _ => 1
  have hC_onesR : C.mulVec onesR = 0 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply, onesR, mul_one, Pi.zero_apply]
    have hsum : (∑ z : R, if G.Adj u.1 z.1 then (1 : ZMod 2) else 0) =
        ((R.filter (G.Adj u.1)).card : ZMod 2) := by
      rw [Finset.sum_boole, card_univ_filter_coe R (G.Adj u.1)]
    rw [hsum]
    exact (even_iff_natCast_zmod2_eq_zero _).mp (hLdeg u.1 u.2).2
  have hCT_onesL : Cᵀ.mulVec onesL = 0 := by
    ext z
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, C, Matrix.of_apply, onesL,
      mul_one, Pi.zero_apply]
    have hsum : (∑ u : L, if G.Adj u.1 z.1 then (1 : ZMod 2) else 0) =
        ((L.filter (fun u => G.Adj u z.1)).card : ZMod 2) := by
      rw [Finset.sum_boole, card_univ_filter_coe L (fun u => G.Adj u z.1)]
    rw [hsum]
    exact (even_iff_natCast_zmod2_eq_zero _).mp (hRdeg z.1 z.2).2
  let K : Matrix L L (ZMod 2) := Matrix.of fun u y => if u = y then 0 else 1
  have hCCT : C * Cᵀ = K := by
    ext u y
    rw [Matrix.mul_apply]
    have hterm :
        ∀ z : R, C u z * Cᵀ z y = if G.Adj u.1 z.1 ∧ G.Adj y.1 z.1 then (1 : ZMod 2) else 0 := by
      intro z
      simp only [C, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hu : G.Adj u.1 z.1 <;> by_cases hy : G.Adj y.1 z.1 <;> simp [hu, hy]
    simp_rw [hterm]
    rw [Finset.sum_boole, card_univ_filter_coe R (fun z => G.Adj u.1 z ∧ G.Adj y.1 z)]
    change ((R.filter (fun z => G.Adj u.1 z ∧ G.Adj y.1 z)).card : ZMod 2) =
      if u = y then 0 else 1
    by_cases huy : u = y
    · subst huy
      have hself : R.filter (fun z => G.Adj u.1 z ∧ G.Adj u.1 z) = R.filter (G.Adj u.1) := by
        ext z; simp
      rw [ite_eq_left rfl, hself]
      exact (even_iff_natCast_zmod2_eq_zero _).mp (hLdeg u.1 u.2).2
    · rw [ite_eq_right huy]
      have hne : u.1 ≠ y.1 := fun h => huy (Subtype.ext h)
      exact (odd_iff_natCast_zmod2_eq_one _).mp (hLcodeg u.1 u.2 y.1 y.2 hne)
  have hK_mulVec : ∀ (v : L → ZMod 2) (u : L), K.mulVec v u = (∑ y : L, v y) + v u := by
    intro v u
    simp only [Matrix.mulVec, dotProduct, K, Matrix.of_apply]
    have hrew : ∀ y : L, (if u = y then (0 : ZMod 2) else 1) * v y =
        v y + (if u = y then v y else 0) := by
      intro y
      rw [zmod2_if_not_eq_eq_one_add u y, add_mul, one_mul]
      by_cases huy : u = y <;> simp [huy]
    simp_rw [hrew, Finset.sum_add_distrib]
    simp
  rcases hcomp.2.2.1 with ⟨uSeed, huSeedL⟩
  let baseL : L := ⟨uSeed, huSeedL⟩
  have hK_onesL : K.mulVec onesL = 0 := by
    rw [← hCCT, ← Matrix.mulVec_mulVec, hCT_onesL, Matrix.mulVec_zero]
  have hL_odd : Odd L.card := by
    have hzero := congr_fun hK_onesL baseL
    rw [hK_mulVec, Pi.zero_apply] at hzero
    have hsum : (∑ y : L, onesL y) = (L.card : ZMod 2) := by
      simp [onesL]
    rw [hsum] at hzero
    exact (odd_iff_natCast_zmod2_eq_one _).mpr ((zmod2_one_add_eq_zero_iff _).mp hzero)
  have hkerK_le : Module.finrank (ZMod 2) (LinearMap.ker K.mulVecLin) ≤ 1 := by
    let evalBase : LinearMap.ker K.mulVecLin →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => v.1 baseL
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective evalBase := by
      intro vLeft vRight hEq
      ext u
      have hvLeft := congr_fun vLeft.2 u
      have hvLeftBase := congr_fun vLeft.2 baseL
      have hvRight := congr_fun vRight.2 u
      have hvRightBase := congr_fun vRight.2 baseL
      simp only [Matrix.mulVecLin_apply, Pi.zero_apply, hK_mulVec] at hvLeft hvLeftBase hvRight hvRightBase
      have hLeft : vLeft.1 u = vLeft.1 baseL :=
        ((zmod2_add_eq_zero_iff _ _).mp hvLeft).symm.trans
          ((zmod2_add_eq_zero_iff _ _).mp hvLeftBase)
      have hRight : vRight.1 u = vRight.1 baseL :=
        ((zmod2_add_eq_zero_iff _ _).mp hvRight).symm.trans
          ((zmod2_add_eq_zero_iff _ _).mp hvRightBase)
      rw [hLeft, hRight]
      exact hEq
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at hle
  have hrange_le : LinearMap.range K.mulVecLin ≤ LinearMap.range C.mulVecLin := by
    rintro y ⟨v, rfl⟩
    refine ⟨Cᵀ.mulVec v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hCCT]
  have hrange_finrank_le := Submodule.finrank_mono hrange_le
  rcases hcomp.2.2.2.1 with ⟨zSeed, hzSeedR⟩
  let baseR : R := ⟨zSeed, hzSeedR⟩
  have hkerC_ge : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker C.mulVecLin) := by
    have honesR_ker : onesR ∈ LinearMap.ker C.mulVecLin := hC_onesR
    let scaleOnes : ZMod 2 →ₗ[ZMod 2] LinearMap.ker C.mulVecLin :=
      { toFun := fun a => ⟨a • onesR, Submodule.smul_mem _ a honesR_ker⟩
        map_add' := fun a b => by
          ext z
          simp only [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        map_smul' := fun a b => by
          ext z
          simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hinj : Function.Injective scaleOnes := by
      intro a b hEq
      have hval := congr_fun (congr_arg Subtype.val hEq) baseR
      simpa [scaleOnes, onesR] using hval
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_self] at hle
  have hrnK := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
  have hrnC := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrnK hrnC
  exact ⟨hL_odd, by omega⟩

/-- Odd-Square Bipartite Component Theorem: every nontrivial bipartite component `(L, R)` between
`N(x)` and `N(w)` for nonadjacent vertices `x, w` in a flat co-Eulerian graph has positive even
degrees, odd pairwise codegrees on both sides, and equal odd side sizes at least three. -/
theorem IsFlatCoEulerian.bipartiteComponent_odd_square [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hnadj : ¬ G.Adj x w)
    {L R : Finset V} (hcomp : IsBipartiteComponent G x w L R) :
    (∀ u ∈ L, (R.filter (G.Adj u)).Nonempty ∧ Even (R.filter (G.Adj u)).card) ∧
    (∀ z ∈ R, (L.filter (fun u => G.Adj u z)).Nonempty ∧
      Even (L.filter (fun u => G.Adj u z)).card) ∧
    (∀ u ∈ L, ∀ y ∈ L, u ≠ y → Odd (R.filter (fun z => G.Adj u z ∧ G.Adj y z)).card) ∧
    (∀ z ∈ R, ∀ z' ∈ R, z ≠ z' → Odd (L.filter (fun u => G.Adj u z ∧ G.Adj u z')).card) ∧
    (Odd L.card ∧ Odd R.card ∧ 3 ≤ L.card ∧ L.card = R.card) := by
  have hnadj' : ¬ G.Adj w x := fun h => hnadj h.symm
  have hLdeg := bipartiteComponent_left_deg hflat hnadj hcomp
  have hRdeg : ∀ z ∈ R, (L.filter (fun u => G.Adj u z)).Nonempty ∧
      Even (L.filter (fun u => G.Adj u z)).card := by
    intro z hz
    have hsym := bipartiteComponent_left_deg hflat hnadj' hcomp.symm z hz
    have hfeq : L.filter (fun u => G.Adj u z) = L.filter (G.Adj z) := by
      ext u; simp [G.adj_comm]
    rwa [hfeq]
  have hLcodeg := bipartiteComponent_left_codeg hflat hnadj hcomp
  have hRcodeg : ∀ z ∈ R, ∀ z' ∈ R, z ≠ z' →
      Odd (L.filter (fun u => G.Adj u z ∧ G.Adj u z')).card := by
    intro z hz z' hz' hne
    have hsym := bipartiteComponent_left_codeg hflat hnadj' hcomp.symm z hz z' hz' hne
    have hfeq : L.filter (fun u => G.Adj u z ∧ G.Adj u z') =
        L.filter (fun u => G.Adj z u ∧ G.Adj z' u) := by
      ext u; simp [G.adj_comm]
    rwa [hfeq]
  obtain ⟨hL_odd, hL_le_R⟩ := bipartiteComponent_left_odd_and_le hflat hnadj hcomp
  obtain ⟨hR_odd, hR_le_L⟩ := bipartiteComponent_left_odd_and_le hflat hnadj' hcomp.symm
  have hLR_eq : L.card = R.card := le_antisymm hL_le_R hR_le_L
  have hL_ge_three : 3 ≤ L.card := by
    rcases hcomp.2.2.1 with ⟨u, huL⟩
    obtain ⟨hne, hev⟩ := hLdeg u huL
    have hpos : 0 < (R.filter (G.Adj u)).card := Finset.card_pos.mpr hne
    have hle : (R.filter (G.Adj u)).card ≤ R.card := Finset.card_le_card (Finset.filter_subset _ _)
    rcases hev with ⟨k, hk⟩
    rcases hL_odd with ⟨m, hm⟩
    omega
  exact ⟨hLdeg, hRdeg, hLcodeg, hRcodeg, hL_odd, hR_odd, hL_ge_three, hLR_eq⟩

/-- If six vertices of `N(w)` have a neighbour in `N(x)` for nonadjacent `x, w` in a flat
co-Eulerian graph, they split into two disjoint `3 × 3` bipartite components. -/
theorem IsFlatCoEulerian.exists_two_disjoint_three_components_of_six_active
    [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hnadj : ¬ G.Adj x w)
    (hactive :
      ((G.neighborFinset w).filter (fun z =>
        (G.neighborFinset x ∩ G.neighborFinset z).Nonempty)).card = 6) :
    ∃ leftFirst rightFirst leftSecond rightSecond : Finset V,
      IsBipartiteComponent G x w leftFirst rightFirst ∧
      IsBipartiteComponent G x w leftSecond rightSecond ∧
      Disjoint leftFirst leftSecond ∧
      Disjoint rightFirst rightSecond ∧
      leftFirst.card = 3 ∧
      rightFirst.card = 3 ∧
      leftSecond.card = 3 ∧
      rightSecond.card = 3 ∧
      rightFirst ∪ rightSecond =
        (G.neighborFinset w).filter (fun z =>
          (G.neighborFinset x ∩ G.neighborFinset z).Nonempty) := by
  set activeR :=
    (G.neighborFinset w).filter (fun z => (G.neighborFinset x ∩ G.neighborFinset z).Nonempty)
  have hR_sub_active : ∀ {L R : Finset V}, IsBipartiteComponent G x w L R → R ⊆ activeR := by
    intro L R hcomp z hzR
    have hzd := (hflat.bipartiteComponent_odd_square hnadj hcomp).2.1 z hzR
    rcases hzd.1 with ⟨u, hu⟩
    rcases Finset.mem_filter.mp hu with ⟨huL, huz⟩
    refine Finset.mem_filter.mpr ⟨hcomp.2.1 hzR, ⟨u, Finset.mem_inter.mpr ⟨hcomp.1 huL, ?_⟩⟩⟩
    exact (SimpleGraph.mem_neighborFinset G z u).mpr huz.symm
  obtain ⟨zFirst, hzFirst⟩ := Finset.card_pos.mp (by omega : 0 < activeR.card)
  rcases Finset.mem_filter.mp hzFirst with ⟨hzFirst_w, ⟨uFirst, huFirst_inter⟩⟩
  rcases Finset.mem_inter.mp huFirst_inter with ⟨huFirst_x, huFirst_z⟩
  have huzFirst : G.Adj uFirst zFirst :=
    ((SimpleGraph.mem_neighborFinset G zFirst uFirst).mp huFirst_z).symm
  obtain ⟨leftFirst, rightFirst, hcompFirst, _, hzFirst_in⟩ :=
    exists_bipartiteComponent_of_edge hnadj huFirst_x hzFirst_w huzFirst
  have hFirst_sub : rightFirst ⊆ activeR := hR_sub_active hcompFirst
  have hFirst_sq := (hflat.bipartiteComponent_odd_square hnadj hcompFirst).2.2.2.2
  have hFirst_card_le : rightFirst.card ≤ activeR.card := Finset.card_le_card hFirst_sub
  have hFirst_lt : rightFirst.card < activeR.card := by
    rcases hFirst_sq.2.1 with ⟨k, hk⟩
    omega
  have hdiff_pos : 0 < (activeR \ rightFirst).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFirst_sub]
    omega
  obtain ⟨zSecond, hzSecond⟩ := Finset.card_pos.mp hdiff_pos
  rcases Finset.mem_sdiff.mp hzSecond with ⟨hzSecond_act, hzSecond_not⟩
  rcases Finset.mem_filter.mp hzSecond_act with ⟨hzSecond_w, ⟨uSecond, huSecond_inter⟩⟩
  rcases Finset.mem_inter.mp huSecond_inter with ⟨huSecond_x, huSecond_z⟩
  have huzSecond : G.Adj uSecond zSecond :=
    ((SimpleGraph.mem_neighborFinset G zSecond uSecond).mp huSecond_z).symm
  obtain ⟨leftSecond, rightSecond, hcompSecond, _, hzSecond_in⟩ :=
    exists_bipartiteComponent_of_edge hnadj huSecond_x hzSecond_w huzSecond
  have hSecond_sub : rightSecond ⊆ activeR := hR_sub_active hcompSecond
  have hSecond_sq := (hflat.bipartiteComponent_odd_square hnadj hcompSecond).2.2.2.2
  have hdisj : Disjoint leftFirst leftSecond ∧ Disjoint rightFirst rightSecond := by
    rcases hcompFirst.eq_or_disjoint hcompSecond with ⟨_, hReq⟩ | hdisj
    · exact (hzSecond_not (hReq ▸ hzSecond_in)).elim
    · exact hdisj
  have hunion_sub : rightFirst ∪ rightSecond ⊆ activeR :=
    Finset.union_subset hFirst_sub hSecond_sub
  have hunion_card : (rightFirst ∪ rightSecond).card = rightFirst.card + rightSecond.card :=
    Finset.card_union_of_disjoint hdisj.2
  have hunion_le : (rightFirst ∪ rightSecond).card ≤ activeR.card :=
    Finset.card_le_card hunion_sub
  have hcards : leftFirst.card = 3 ∧ rightFirst.card = 3 ∧
      leftSecond.card = 3 ∧ rightSecond.card = 3 := by
    omega
  have hunion_eq : rightFirst ∪ rightSecond = activeR :=
    Finset.eq_of_subset_of_card_le hunion_sub (by omega)
  exact ⟨leftFirst, rightFirst, leftSecond, rightSecond,
    hcompFirst, hcompSecond, hdisj.1, hdisj.2,
    hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2, hunion_eq⟩

end BipartiteComponents

section BlockParity

/-- Four-line block parity theorem: in an incidence relation where every column has even weight
and every pair of distinct columns has odd overlap, any subset of columns meeting every row in
zero or oddly many entries has size zero or odd. -/
theorem oddSquareBlock_subset_zero_or_odd {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {R : α → β → Prop} [DecidableRel R]
    (heven : ∀ b : β, Even (Finset.univ.filter (fun a => R a b)).card)
    (hodd : ∀ b b' : β, b ≠ b' → Odd (Finset.univ.filter (fun a => R a b ∧ R a b')).card)
    {T : Finset β}
    (hT : ∀ a : α, (T.filter (R a)).card = 0 ∨ Odd (T.filter (R a)).card) :
    T.card = 0 ∨ Odd T.card := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hcard_ne, hnot_odd⟩
  have heven_T : Even T.card := Nat.not_odd_iff_even.mp hnot_odd
  obtain ⟨pivot, hpivot⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne)
  let rowParity : α → ZMod 2 := fun a => ((T.filter (R a)).card : ZMod 2)
  have hleft : ∑ a : α, (if R a pivot then (1 : ZMod 2) else 0) * rowParity a = 0 := by
    have hterm : ∀ a : α, (if R a pivot then (1 : ZMod 2) else 0) * rowParity a =
        if R a pivot then 1 else 0 := by
      intro a
      by_cases hR : R a pivot
      · have hpos : (T.filter (R a)).card ≠ 0 :=
          Finset.card_ne_zero.mpr ⟨pivot, Finset.mem_filter.mpr ⟨hpivot, hR⟩⟩
        have hodd_a : Odd (T.filter (R a)).card := (hT a).resolve_left hpos
        simp [hR, rowParity, (odd_iff_natCast_zmod2_eq_one _).mp hodd_a]
      · simp [hR]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    exact (even_iff_natCast_zmod2_eq_zero _).mp (heven pivot)
  have hright : ∑ a : α, (if R a pivot then (1 : ZMod 2) else 0) * rowParity a = 1 := by
    have hexp : ∀ a : α, rowParity a = ∑ b ∈ T, if R a b then (1 : ZMod 2) else 0 := by
      intro a
      simp [rowParity, Finset.sum_boole]
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b ∈ T,
        (∑ a : α, (if R a pivot then (1 : ZMod 2) else 0) * (if R a b then 1 else 0)) =
          1 + (if b = pivot then (1 : ZMod 2) else 0) := by
      intro b _
      have hprod : ∀ a : α,
          (if R a pivot then (1 : ZMod 2) else 0) * (if R a b then 1 else 0) =
            if R a pivot ∧ R a b then 1 else 0 := by
        intro a
        by_cases hLeft : R a pivot <;> by_cases hRight : R a b <;> simp [hLeft, hRight]
      simp_rw [hprod]
      rw [Finset.sum_boole]
      by_cases hbp : b = pivot
      · subst hbp
        have hself : Finset.univ.filter (fun a => R a b ∧ R a b) =
            Finset.univ.filter (fun a => R a b) := by
          ext a; simp
        rw [hself, (even_iff_natCast_zmod2_eq_zero _).mp (heven b), ite_eq_left rfl]
        decide
      · rw [(odd_iff_natCast_zmod2_eq_one _).mp (hodd pivot b (Ne.symm hbp)), ite_eq_right hbp, add_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    simp [hpivot, (even_iff_natCast_zmod2_eq_zero _).mp heven_T]
  rw [hleft] at hright
  exact absurd hright (by decide)

end BlockParity

section LocalBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma mem_localBlock_self {G : SimpleGraph V} [DecidableRel G.Adj] {x u : V}
    (hu : u ∈ G.neighborFinset x) :
    u ∈ localBlock G x u := by
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp hu
  simp only [localBlock, hxu, ↓reduceDIte]
  exact mem_bipartiteLeftComponent.mpr ⟨hxu, Relation.ReflTransGen.refl⟩

lemma localBlock_subset_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] (x u : V) :
    localBlock G x u ⊆ G.neighborFinset x := by
  unfold localBlock
  split_ifs with hu
  · exact bipartiteLeftComponent_subset G x x (Sum.inl ⟨u, hu⟩)
  · exact Finset.empty_subset _

lemma localBlock_eq_of_mem {G : SimpleGraph V} [DecidableRel G.Adj] {x u v : V}
    (hu : u ∈ G.neighborFinset x) (hv : v ∈ localBlock G x u) :
    localBlock G x v = localBlock G x u := by
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp hu
  simp only [localBlock, hxu, ↓reduceDIte] at hv ⊢
  rcases mem_bipartiteLeftComponent.mp hv with ⟨hxv, hreach⟩
  simp only [hxv, ↓reduceDIte]
  ext y
  simp only [mem_bipartiteLeftComponent]
  constructor
  · rintro ⟨hxy, hvy⟩
    exact ⟨hxy, Relation.ReflTransGen.trans hreach hvy⟩
  · rintro ⟨hxy, huy⟩
    exact ⟨hxy, Relation.ReflTransGen.trans (bipartiteReach_symm G x x hreach) huy⟩

lemma localBlocks_subset_neighborFinset {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    {P : Finset V} (hP : P ∈ localBlocks G x) :
    P ⊆ G.neighborFinset x := by
  rcases Finset.mem_image.mp hP with ⟨u, _, rfl⟩
  exact localBlock_subset_neighborFinset x u

lemma localBlocks_nonempty {G : SimpleGraph V} [DecidableRel G.Adj] {x : V}
    {P : Finset V} (hP : P ∈ localBlocks G x) :
    P.Nonempty := by
  rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
  exact ⟨u, mem_localBlock_self hu⟩

lemma localBlocks_pairwiseDisjoint (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (localBlocks G x : Set (Finset V)).PairwiseDisjoint id := by
  intro P hP Q hQ hne
  by_contra hnot
  rw [Finset.not_disjoint_iff] at hnot
  rcases hnot with ⟨v, hvP, hvQ⟩
  rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hQ with ⟨y, hy, rfl⟩
  have hPu : localBlock G x v = localBlock G x u := localBlock_eq_of_mem hu hvP
  have hQy : localBlock G x v = localBlock G x y := localBlock_eq_of_mem hy hvQ
  exact hne (hPu.symm.trans hQy)

lemma localBlocks_biUnion (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (localBlocks G x).biUnion id = G.neighborFinset x := by
  ext u
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨P, hP, huP⟩
    exact localBlocks_subset_neighborFinset hP huP
  · intro hu
    exact ⟨localBlock G x u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, mem_localBlock_self hu⟩

lemma sum_card_localBlocks (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ P ∈ localBlocks G x, P.card = (G.neighborFinset x).card := by
  have hcard := Finset.card_biUnion (localBlocks_pairwiseDisjoint G x)
  rw [localBlocks_biUnion] at hcard
  simpa only [id_eq] using hcard.symm

/-- For a non-isolated local block `P`, its right-side twin in `bipartiteStep G x x` is also a
canonical local block and forms a bipartite component with `P`. -/
private lemma localBlock_singleton_or_component {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V} {P : Finset V} (hP : P ∈ localBlocks G x) :
    (P.card = 1 ∧ ∀ u ∈ P, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) ∨
    (∃ Q ∈ localBlocks G x, IsBipartiteComponent G x x P Q) := by
  rcases Finset.mem_image.mp hP with ⟨u, hu, rfl⟩
  have hxu : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp hu
  let seed : Sum {a : V // G.Adj x a} {b : V // G.Adj x b} := Sum.inl ⟨u, hxu⟩
  set L := bipartiteLeftComponent G x x seed
  set R := bipartiteRightComponent G x x seed
  have hP_eq : localBlock G x u = L := by simp [localBlock, hxu, L, seed]
  rw [hP_eq]
  by_cases hRne : R.Nonempty
  · right
    rcases hRne with ⟨z, hzR⟩
    rcases mem_bipartiteRightComponent.mp hzR with ⟨hxz, huz⟩
    have hz_nbr : z ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x z).mpr hxz
    have hR_eq : R = localBlock G x z := by
      simp only [localBlock, hxz, ↓reduceDIte]
      ext v
      dsimp only [R]
      rw [mem_bipartiteRightComponent, mem_bipartiteLeftComponent]
      constructor
      · rintro ⟨hxv, hreach⟩
        have hzz : Relation.ReflTransGen (bipartiteStep G x x)
            (Sum.inr ⟨z, hxz⟩) (Sum.inr ⟨v, hxv⟩) :=
          Relation.ReflTransGen.trans (bipartiteReach_symm G x x huz) hreach
        exact ⟨hxv, bipartiteReach_swap G x x hzz⟩
      · rintro ⟨hxv, hreach⟩
        have hzz : Relation.ReflTransGen (bipartiteStep G x x)
            (Sum.inr ⟨z, hxz⟩) (Sum.inr ⟨v, hxv⟩) :=
          bipartiteReach_swap G x x hreach
        exact ⟨hxv, Relation.ReflTransGen.trans huz hzz⟩
    have hR_mem : R ∈ localBlocks G x := by
      rw [hR_eq]
      exact Finset.mem_image.mpr ⟨z, hz_nbr, rfl⟩
    have hLne : L.Nonempty := ⟨u, mem_bipartiteLeftComponent.mpr ⟨hxu, Relation.ReflTransGen.refl⟩⟩
    exact ⟨R, hR_mem, isBipartiteComponent_of_components seed hLne ⟨z, hzR⟩⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hRne
    have hno_edge : ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v := by
      intro v hv huv
      have hxv : G.Adj x v := (SimpleGraph.mem_neighborFinset G x v).mp hv
      have hvR : v ∈ R := mem_bipartiteRightComponent.mpr ⟨hxv, Relation.ReflTransGen.single huv⟩
      rw [hRne] at hvR
      exact Finset.notMem_empty v hvR
    have hL_eq : L = {u} := by
      ext y
      dsimp only [L]
      rw [mem_bipartiteLeftComponent, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hreach⟩
        rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨q, hstep, _⟩
        · exact (congr_arg Subtype.val (Sum.inl.inj hEq)).symm
        · cases q with
          | inl _ => exact hstep.elim
          | inr v =>
            exact (hno_edge v.1 ((SimpleGraph.mem_neighborFinset G x v.1).mpr v.2) hstep).elim
      · rintro rfl
        exact ⟨hxu, Relation.ReflTransGen.refl⟩
    rw [hL_eq]
    refine ⟨Finset.card_singleton u, ?_⟩
    intro a ha v hv
    rw [Finset.mem_singleton.mp ha]
    exact hno_edge v hv

/-- Every canonical local block in a flat co-Eulerian graph has odd cardinality. -/
theorem IsFlatCoEulerian.localBlocks_odd_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x : V} {P : Finset V} (hP : P ∈ localBlocks G x) :
    Odd P.card := by
  rcases localBlock_singleton_or_component hP with ⟨hcard, _⟩ | ⟨Q, _, hcomp⟩
  · rw [hcard]
    exact ⟨0, rfl⟩
  · exact (hflat.bipartiteComponent_odd_square (G.loopless.irrefl x) hcomp).2.2.2.2.1

/-- If `x` has even degree in a flat co-Eulerian graph, then `N(x)` splits into evenly many
canonical local blocks. -/
theorem IsFlatCoEulerian.even_localBlockCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x : V} (hdeg : Even (G.neighborFinset x).card) :
    Even (localBlockCount G x) := by
  rw [even_iff_natCast_zmod2_eq_zero]
  have hsum : (∑ P ∈ localBlocks G x, (P.card : ZMod 2)) =
      ((G.neighborFinset x).card : ZMod 2) := by
    rw [← Nat.cast_sum, sum_card_localBlocks]
  have hones : ∀ P ∈ localBlocks G x, (P.card : ZMod 2) = 1 := fun P hP =>
    (odd_iff_natCast_zmod2_eq_one _).mp (hflat.localBlocks_odd_card hP)
  rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [localBlockCount, hsum]
  exact (even_iff_natCast_zmod2_eq_zero _).mp hdeg

/-- Every vertex in `N(x)` has evenly many neighbours inside each canonical local block of `x`. -/
theorem IsFlatCoEulerian.localBlocks_adj_even_in_nbr {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x : V} {P : Finset V} (hP : P ∈ localBlocks G x)
    {v : V} (hv : v ∈ G.neighborFinset x) :
    Even (P.filter (G.Adj v)).card := by
  rcases localBlock_singleton_or_component hP with ⟨_, hno⟩ | ⟨Q, _, hcomp⟩
  · have hempty : P.filter (G.Adj v) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hu huv
      exact hno u hu v hv huv.symm
    rw [hempty]
    exact ⟨0, rfl⟩
  · by_cases hvQ : v ∈ Q
    · have hfeq : P.filter (G.Adj v) = P.filter (fun u => G.Adj u v) := by
        ext u; simp [G.adj_comm]
      rw [hfeq]
      exact (hflat.bipartiteComponent_odd_square (G.loopless.irrefl x) hcomp).2.1 v hvQ |>.2
    · have hempty : P.filter (G.Adj v) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu huv
        exact hvQ (hcomp.2.2.2.2.1 u hu v hv huv.symm)
      rw [hempty]
      exact ⟨0, rfl⟩

/-- For a closed (non-bipartite) local block `P` of `x` and any non-neighbour `w ≠ x`, the
neighbours of `w` in `P` form a triple-odd subset of the induced odd-square graph on `P`. -/
theorem IsFlatCoEulerian.localBlock_nonBipartite_isTripleOddSubset
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hwx : w ≠ x) (hnadj : ¬ G.Adj x w)
    {P : Finset V} (hP : P ∈ localBlocks G x)
    (hclosed : ∀ u ∈ P, ∀ v ∈ G.neighborFinset x, G.Adj u v → v ∈ P) :
    IsTripleOddSubset (fun u v : P => G.Adj u.1 v.1)
      (Finset.univ.filter fun u : P => G.Adj w u.1) := by
  intro y
  have hxy : G.Adj x y.1 := (SimpleGraph.mem_neighborFinset G x y.1).mp
    (localBlocks_subset_neighborFinset hP y.2)
  have hyx : x ≠ y.1 := hxy.ne
  have hwy : w ≠ y.1 := fun h => hnadj (h ▸ hxy)
  have hcard_eq :
      ((Finset.univ.filter fun u : P => G.Adj w u.1).filter (fun u : P => G.Adj y.1 u.1)).card =
        (tripleNeighbors G x w y.1).card := by
    rw [Finset.filter_filter, card_univ_filter_coe P (fun u => G.Adj w u ∧ G.Adj y.1 u)]
    congr 1
    ext u
    simp only [Finset.mem_filter, mem_tripleNeighbors]
    constructor
    · rintro ⟨huP, hwu, hyu⟩
      exact ⟨(SimpleGraph.mem_neighborFinset G x u).mp (localBlocks_subset_neighborFinset hP huP),
        hwu, hyu⟩
    · rintro ⟨hxu, hwu, hyu⟩
      exact ⟨hclosed y.1 y.2 u ((SimpleGraph.mem_neighborFinset G x u).mpr hxu) hyu, hwu, hyu⟩
  rw [hcard_eq]
  by_cases hne : (tripleNeighbors G x w y.1).Nonempty
  · exact Or.inr (hflat.odd_tripleNeighbors hwx.symm hyx hwy hne)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact Or.inl (by simp [hne])

/-- For a bipartite-half pair `(P, Q)` of local blocks of `x` and any non-neighbour `w ≠ x`, each
vertex of `P` meets `N(w) ∩ Q` in zero or oddly many vertices. -/
theorem IsFlatCoEulerian.localBlock_bipartite_row_zero_or_odd
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hwx : w ≠ x) (hnadj : ¬ G.Adj x w)
    {P Q : Finset V} (hP : P ∈ localBlocks G x) (hQ : Q ∈ localBlocks G x)
    (hclosed : ∀ u ∈ P, ∀ v ∈ G.neighborFinset x, G.Adj u v → v ∈ Q) :
    ∀ a : P,
      ((Finset.univ.filter fun v : Q => G.Adj w v.1).filter (fun v : Q => G.Adj a.1 v.1)).card = 0 ∨
      Odd ((Finset.univ.filter fun v : Q => G.Adj w v.1).filter (fun v : Q => G.Adj a.1 v.1)).card := by
  intro a
  have hxa : G.Adj x a.1 := (SimpleGraph.mem_neighborFinset G x a.1).mp
    (localBlocks_subset_neighborFinset hP a.2)
  have hax : x ≠ a.1 := hxa.ne
  have hwa : w ≠ a.1 := fun h => hnadj (h ▸ hxa)
  have hcard_eq :
      ((Finset.univ.filter fun v : Q => G.Adj w v.1).filter (fun v : Q => G.Adj a.1 v.1)).card =
        (tripleNeighbors G x w a.1).card := by
    rw [Finset.filter_filter, card_univ_filter_coe Q (fun v => G.Adj w v ∧ G.Adj a.1 v)]
    congr 1
    ext v
    simp only [Finset.mem_filter, mem_tripleNeighbors]
    constructor
    · rintro ⟨hvQ, hwv, hav⟩
      exact ⟨(SimpleGraph.mem_neighborFinset G x v).mp (localBlocks_subset_neighborFinset hQ hvQ),
        hwv, hav⟩
    · rintro ⟨hxv, hwv, hav⟩
      exact ⟨hclosed a.1 a.2 v ((SimpleGraph.mem_neighborFinset G x v).mpr hxv) hav, hwv, hav⟩
  rw [hcard_eq]
  by_cases hne : (tripleNeighbors G x w a.1).Nonempty
  · exact Or.inr (hflat.odd_tripleNeighbors hwx.symm hax hwa hne)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact Or.inl (by simp [hne])

/-- Every vertex `w ≠ x` nonadjacent to `x` has either zero or oddly many neighbours in each
canonical local block of `x`. -/
theorem IsFlatCoEulerian.localBlocks_touch_zero_or_odd {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x w : V} (hwx : w ≠ x) (hnadj : ¬ G.Adj x w)
    {P : Finset V} (hP : P ∈ localBlocks G x) :
    (P.filter (G.Adj w)).card = 0 ∨ Odd (P.filter (G.Adj w)).card := by
  rcases localBlock_singleton_or_component hP with ⟨hcard, _⟩ | ⟨Q, hQ, hcomp⟩
  · have hle : (P.filter (G.Adj w)).card ≤ 1 := by
      calc (P.filter (G.Adj w)).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := hcard
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hZero | hOne
    · exact Or.inl hZero
    · exact Or.inr ⟨0, by omega⟩
  · have hsq := hflat.bipartiteComponent_odd_square (G.loopless.irrefl x) hcomp
    let T : Finset P := Finset.univ.filter (fun u : P => G.Adj w u.1)
    have hT_card : T.card = (P.filter (G.Adj w)).card := card_univ_filter_coe P (G.Adj w)
    rw [← hT_card]
    refine oddSquareBlock_subset_zero_or_odd (R := fun (b : Q) (a : P) => G.Adj b.1 a.1) ?_ ?_ ?_
    · intro a
      have hcard_eq : (Finset.univ.filter (fun b : Q => G.Adj b.1 a.1)).card =
          (Q.filter (G.Adj a.1)).card := by
        rw [card_univ_filter_coe Q (fun b => G.Adj b a.1)]
        congr 1; ext b; simp [G.adj_comm]
      rw [hcard_eq]
      exact (hsq.1 a.1 a.2).2
    · intro a a' hne
      have hne_val : a.1 ≠ a'.1 := fun h => hne (Subtype.ext h)
      have hcard_eq : (Finset.univ.filter (fun b : Q => G.Adj b.1 a.1 ∧ G.Adj b.1 a'.1)).card =
          (Q.filter (fun b => G.Adj a.1 b ∧ G.Adj a'.1 b)).card := by
        rw [card_univ_filter_coe Q (fun b => G.Adj b a.1 ∧ G.Adj b a'.1)]
        congr 1; ext b; simp [G.adj_comm]
      rw [hcard_eq]
      exact hsq.2.2.1 a.1 a.2 a'.1 a'.2 hne_val
    · intro b
      exact hflat.localBlock_bipartite_row_zero_or_odd hwx hnadj hQ hP
        (fun z hz u hu hzu => hcomp.2.2.2.2.2.1 z hz u hu hzu.symm) b

/-- Trichotomy for canonical local blocks of `N(x)` in a flat co-Eulerian graph: every block is
either an isolated singleton, a closed non-bipartite odd-square component of odd order at least
three, or half of a disjoint odd-square bipartite pair of equal odd orders at least three. -/
theorem IsFlatCoEulerian.localBlocks_trichotomy {G : SimpleGraph V} [DecidableRel G.Adj]
    (hflat : IsFlatCoEulerian G) {x : V} {P : Finset V} (hP : P ∈ localBlocks G x) :
    (P.card = 1 ∧ ∀ u ∈ P, ∀ v ∈ G.neighborFinset x, ¬ G.Adj u v) ∨
    (3 ≤ P.card ∧ Odd P.card ∧
      (∀ u ∈ P, ∀ v ∈ G.neighborFinset x, G.Adj u v → v ∈ P) ∧
      IsOddSquareGraph (fun u v : P => G.Adj u.1 v.1)) ∨
    (3 ≤ P.card ∧ Odd P.card ∧
      ∃ Q ∈ localBlocks G x, Q ≠ P ∧ Disjoint P Q ∧ P.card = Q.card ∧
        (∀ u ∈ P, ∀ v ∈ G.neighborFinset x, G.Adj u v → v ∈ Q) ∧
        (∀ v ∈ Q, ∀ u ∈ G.neighborFinset x, G.Adj u v → u ∈ P) ∧
        IsOddSquareBipartite (fun u : P => fun v : Q => G.Adj u.1 v.1)) := by
  rcases localBlock_singleton_or_component hP with hsing | ⟨Q, hQ, hcomp⟩
  · exact Or.inl hsing
  · have hsq := hflat.bipartiteComponent_odd_square (G.loopless.irrefl x) hcomp
    by_cases hQP : Q = P
    · subst hQP
      right; left
      refine ⟨hsq.2.2.2.2.2.2.1, hsq.2.2.2.2.1, hcomp.2.2.2.2.1, ?_⟩
      refine ⟨fun u => G.loopless.irrefl u.1, fun _ _ huv => huv.symm, ?_, ?_⟩
      · intro u
        rw [nonempty_univ_filter_coe_iff Q (G.Adj u.1), card_univ_filter_coe Q (G.Adj u.1)]
        exact hsq.1 u.1 u.2
      · intro u v huv
        rw [card_univ_filter_coe Q (fun k => G.Adj u.1 k ∧ G.Adj v.1 k)]
        exact hsq.2.2.1 u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))
    · right; right
      have hdisj : Disjoint P Q :=
        localBlocks_pairwiseDisjoint G x hP hQ (Ne.symm hQP)
      refine ⟨hsq.2.2.2.2.2.2.1, hsq.2.2.2.2.1, Q, hQ, hQP, hdisj, hsq.2.2.2.2.2.2.2,
        hcomp.2.2.2.2.1, hcomp.2.2.2.2.2.1, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · intro a
        rw [nonempty_univ_filter_coe_iff Q (G.Adj a.1), card_univ_filter_coe Q (G.Adj a.1)]
        exact hsq.1 a.1 a.2
      · intro b
        rw [nonempty_univ_filter_coe_iff P (fun a => G.Adj a b.1),
          card_univ_filter_coe P (fun a => G.Adj a b.1)]
        exact hsq.2.1 b.1 b.2
      · intro a b hab
        rw [card_univ_filter_coe Q (fun y => G.Adj a.1 y ∧ G.Adj b.1 y)]
        exact hsq.2.2.1 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))

omit [Fintype V] [DecidableEq V] in
private lemma exists_boundary_edge_of_walk {G : SimpleGraph V} {S : Finset V}
    {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a b : V, a ∈ S ∧ b ∉ S ∧ G.Adj a b := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab _ ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, b, hu, hb, hab⟩

/-- Unified All-Touching Block Theorem: if every distance-two vertex from `x` has a neighbour in a
single canonical local block `P` of `x` in a connected Eulerian flat co-Eulerian graph, then every
vertex distinct from and nonadjacent to `x` lies at distance two from `x`, `distTwo G x` has odd
cardinality, and the graph has even order. -/
theorem IsFlatCoEulerian.even_card_of_all_distTwo_touch_block
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} {P : Finset V} (hP : P ∈ localBlocks G x)
    (htouch : ∀ w ∈ distTwo G x, (P.filter (G.Adj w)).Nonempty) :
    (∀ z : V, z ≠ x → ¬ G.Adj x z → z ∈ distTwo G x) ∧
    Odd (distTwo G x).card ∧
    Even (Fintype.card V) := by
  have hall_distTwo : ∀ z : V, z ≠ x → ¬ G.Adj x z → z ∈ distTwo G x := by
    intro z hzx hxz
    by_contra hz_not
    let ball : Finset V := insert x (G.neighborFinset x ∪ distTwo G x)
    have hx_ball : x ∈ ball := Finset.mem_insert_self x _
    have hz_ball : z ∉ ball := by
      simp only [ball, Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset]
      rintro (rfl | h | h)
      · exact hzx rfl
      · exact hxz h
      · exact hz_not h
    rcases hconn x z with ⟨p⟩
    obtain ⟨a, b, ha_ball, hb_ball, hab⟩ := exists_boundary_edge_of_walk p hx_ball hz_ball
    have hbx : b ≠ x := fun h => hb_ball (h ▸ hx_ball)
    have hxb : ¬ G.Adj x b := fun h =>
      hb_ball (Finset.mem_insert_of_mem (Finset.mem_union_left _
        ((SimpleGraph.mem_neighborFinset G x b).mpr h)))
    have hb_not_distTwo : b ∉ distTwo G x := fun h =>
      hb_ball (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    have hb_no_comm : ∀ y : V, ¬ (G.Adj x y ∧ G.Adj b y) := by
      intro y ⟨hxy, hby⟩
      exact hb_not_distTwo (Finset.mem_filter.mpr
        ⟨Finset.mem_univ b, hbx, hxb, ⟨y, mem_commonNeighbors.mpr ⟨hxy, hby⟩⟩⟩)
    have ha_distTwo : a ∈ distTwo G x := by
      simp only [ball, Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset] at ha_ball
      rcases ha_ball with rfl | hxa | ha_mem
      · exact (hxb hab).elim
      · exact (hb_no_comm a ⟨hxa, hab.symm⟩).elim
      · exact ha_mem
    obtain ⟨u, hu_filt⟩ := htouch a ha_distTwo
    rcases Finset.mem_filter.mp hu_filt with ⟨huP, hau⟩
    have hu_nbr : u ∈ G.neighborFinset x := localBlocks_subset_neighborFinset hP huP
    have ha_nbr : a ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm
    obtain ⟨L, R, hcomp, _, _⟩ := exists_bipartiteComponent_of_edge hxb hu_nbr ha_nbr hau.symm
    have hsq := hflat.bipartiteComponent_odd_square hxb hcomp
    have hR_sub : R ⊆ distTwo G x := by
      intro w hwR
      have hbw : G.Adj b w := (SimpleGraph.mem_neighborFinset G b w).mp (hcomp.2.1 hwR)
      have hwx : w ≠ x := fun h => hxb (h ▸ hbw.symm)
      have hxw : ¬ G.Adj x w := fun h => hb_no_comm w ⟨h, hbw⟩
      rcases (hsq.2.1 w hwR).1 with ⟨y, hy_filt⟩
      rcases Finset.mem_filter.mp hy_filt with ⟨hyL, hyw⟩
      have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp (hcomp.1 hyL)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, hwx, hxw, ⟨y, mem_commonNeighbors.mpr ⟨hxy, hyw.symm⟩⟩⟩
    have hsum_R :
        (∑ w ∈ R, ∑ y ∈ P ∩ L, if G.Adj y w then (1 : ZMod 2) else 0) = 1 := by
      have hinner : ∀ w ∈ R,
          (∑ y ∈ P ∩ L, if G.Adj y w then (1 : ZMod 2) else 0) = 1 := by
        intro w hwR
        have hw_distTwo : w ∈ distTwo G x := hR_sub hwR
        rcases Finset.mem_filter.mp hw_distTwo with ⟨_, hwx, hxw, _⟩
        have hfeq : (P ∩ L).filter (fun y => G.Adj y w) = P.filter (G.Adj w) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_inter, G.adj_comm y w]
          constructor
          · rintro ⟨⟨hyP, _⟩, hwy⟩
            exact ⟨hyP, hwy⟩
          · rintro ⟨hyP, hwy⟩
            have hy_nbr : y ∈ G.neighborFinset x := localBlocks_subset_neighborFinset hP hyP
            exact ⟨⟨hyP, hcomp.2.2.2.2.2.1 w hwR y hy_nbr hwy.symm⟩, hwy⟩
        rw [Finset.sum_boole, hfeq]
        have hpos : (P.filter (G.Adj w)).card ≠ 0 := Finset.card_ne_zero.mpr (htouch w hw_distTwo)
        have hodd_w : Odd (P.filter (G.Adj w)).card :=
          (hflat.localBlocks_touch_zero_or_odd hwx hxw hP).resolve_left hpos
        exact (odd_iff_natCast_zmod2_eq_one _).mp hodd_w
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (odd_iff_natCast_zmod2_eq_one _).mp hsq.2.2.2.2.2.1
    have hsum_L :
        (∑ w ∈ R, ∑ y ∈ P ∩ L, if G.Adj y w then (1 : ZMod 2) else 0) = 0 := by
      rw [Finset.sum_comm]
      have hinner : ∀ y ∈ P ∩ L,
          (∑ w ∈ R, if G.Adj y w then (1 : ZMod 2) else 0) = 0 := by
        intro y hy
        rw [Finset.sum_boole]
        exact (even_iff_natCast_zmod2_eq_zero _).mp (hsq.1 y (Finset.mem_inter.mp hy).2).2
      rw [Finset.sum_congr rfl hinner, Finset.sum_const_zero]
    rw [hsum_L] at hsum_R
    exact absurd hsum_R (by decide)
  -- Show `Odd (distTwo G x).card` using `A^2 = 0` on the indicator vector of `P`.
  let indP : V → ZMod 2 := fun u => if u ∈ P then 1 else 0
  let vecP : V → ZMod 2 := (adjMatrixZ2 G).mulVec indP
  have hdot_zero : dotProduct vecP vecP = 0 := by
    have hsq := adjMatrixZ2_sq_eq_zero G heul hflat.1
    calc dotProduct vecP vecP
        = dotProduct ((adjMatrixZ2 G).mulVec indP) ((adjMatrixZ2 G).mulVec indP) := rfl
      _ = ∑ v : V, (∑ u : V, adjMatrixZ2 G v u * indP u) *
            (∑ w : V, adjMatrixZ2 G v w * indP w) := rfl
      _ = ∑ u : V, indP u * ∑ w : V, (adjMatrixZ2 G * adjMatrixZ2 G) u w * indP w := by
          have hexp :
              (∑ v : V, (∑ u : V, adjMatrixZ2 G v u * indP u) *
                  (∑ w : V, adjMatrixZ2 G v w * indP w)) =
                ∑ v : V, ∑ u : V, ∑ w : V,
                  indP u * (adjMatrixZ2 G u v * adjMatrixZ2 G v w) * indP w := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hsymm : adjMatrixZ2 G v u = adjMatrixZ2 G u v := by
              simp [adjMatrixZ2_apply, G.adj_comm]
            rw [hsymm]
            ring
          rw [hexp, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := by simp [hsq]
  have hvecP_val : ∀ v : V, vecP v = ((P.filter (G.Adj v)).card : ZMod 2) := by
    intro v
    simp only [vecP, Matrix.mulVec, dotProduct, indP, adjMatrixZ2_apply]
    have hterm : ∀ u : V,
        (if G.Adj v u then (1 : ZMod 2) else 0) * (if u ∈ P then 1 else 0) =
          if u ∈ P ∧ G.Adj v u then 1 else 0 := by
      intro u
      by_cases hadj : G.Adj v u <;> by_cases hmem : u ∈ P <;> simp [hadj, hmem]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 2
    ext u
    simp
  have hvecP_eq : ∀ v : V, vecP v = if v = x ∨ v ∈ distTwo G x then 1 else 0 := by
    intro v
    rw [hvecP_val]
    by_cases hvx : v = x
    · subst hvx
      have hfilt : P.filter (G.Adj v) = P := by
        ext u
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro huP
        exact (SimpleGraph.mem_neighborFinset G v u).mp (localBlocks_subset_neighborFinset hP huP)
      rw [hfilt, ite_eq_left (Or.inl rfl)]
      exact (odd_iff_natCast_zmod2_eq_one _).mp (hflat.localBlocks_odd_card hP)
    · by_cases hxv : G.Adj x v
      · have hv_not_distTwo : v ∉ distTwo G x := by simp [distTwo, hxv]
        rw [ite_eq_right (by tauto)]
        exact (even_iff_natCast_zmod2_eq_zero _).mp
          (hflat.localBlocks_adj_even_in_nbr hP ((SimpleGraph.mem_neighborFinset G x v).mpr hxv))
      · have hv_distTwo : v ∈ distTwo G x := hall_distTwo v hvx hxv
        rw [ite_eq_left (Or.inr hv_distTwo)]
        have hpos : (P.filter (G.Adj v)).card ≠ 0 := Finset.card_ne_zero.mpr (htouch v hv_distTwo)
        have hodd_v := (hflat.localBlocks_touch_zero_or_odd hvx hxv hP).resolve_left hpos
        exact (odd_iff_natCast_zmod2_eq_one _).mp hodd_v
  have hdot_sum : dotProduct vecP vecP = ∑ v : V, vecP v := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun v _ => zmod2_mul_self (vecP v)
  have hx_not_distTwo : x ∉ distTwo G x := by simp [distTwo]
  have hsum_val : (∑ v : V, vecP v) = 1 + ((distTwo G x).card : ZMod 2) := by
    simp_rw [hvecP_eq]
    rw [Finset.sum_boole]
    have hfilt : Finset.univ.filter (fun v : V => v = x ∨ v ∈ distTwo G x) =
        insert x (distTwo G x) := by
      ext v
      simp
    rw [hfilt, Finset.card_insert_of_notMem hx_not_distTwo, Nat.cast_add, Nat.cast_one, add_comm]
  have hdistTwo_odd : Odd (distTwo G x).card := by
    rw [hdot_sum, hsum_val, add_comm] at hdot_zero
    exact (odd_iff_natCast_zmod2_eq_one _).mpr ((zmod2_one_add_eq_zero_iff _).mp hdot_zero)
  -- Partition `Finset.univ` into `{x}`, `G.neighborFinset x`, and `distTwo G x`.
  have huniv_eq : (Finset.univ : Finset V) = insert x (G.neighborFinset x ∪ distTwo G x) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      true_iff]
    by_cases hvx : v = x
    · exact Or.inl hvx
    · by_cases hxv : G.Adj x v
      · exact Or.inr (Or.inl hxv)
      · exact Or.inr (Or.inr (hall_distTwo v hvx hxv))
  have hx_not_union : x ∉ G.neighborFinset x ∪ distTwo G x := by
    simp [distTwo]
  have hdisj_nbr_distTwo : Disjoint (G.neighborFinset x) (distTwo G x) := by
    rw [Finset.disjoint_left]
    intro v hv_nbr hv_distTwo
    exact (Finset.mem_filter.mp hv_distTwo).2.2.1 ((SimpleGraph.mem_neighborFinset G x v).mp hv_nbr)
  have hcard_V : Fintype.card V = 1 + (G.neighborFinset x).card + (distTwo G x).card := by
    rw [← Finset.card_univ, huniv_eq, Finset.card_insert_of_notMem hx_not_union,
      Finset.card_union_of_disjoint hdisj_nbr_distTwo]
    omega
  have heven_V : Even (Fintype.card V) := by
    rcases heul x with ⟨a, ha⟩
    rcases hdistTwo_odd with ⟨b, hb⟩
    exact ⟨a + b + 1, by omega⟩
  exact ⟨hall_distTwo, hdistTwo_odd, heven_V⟩

/-- Universal Two-Block Even-Order Theorem: if a vertex `x` in a connected Eulerian flat
co-Eulerian graph has exactly two canonical local blocks, then the graph has even order. -/
theorem IsFlatCoEulerian.even_card_of_two_localBlocks
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G) (heul : IsEulerian G)
    {x : V} (htwo : localBlockCount G x = 2) :
    Even (Fintype.card V) := by
  obtain ⟨firstBlock, secondBlock, hne, hpair⟩ := Finset.card_eq_two.mp htwo
  have hfirst_mem : firstBlock ∈ localBlocks G x := by rw [hpair]; simp
  have hsecond_mem : secondBlock ∈ localBlocks G x := by rw [hpair]; simp
  have hdisj : Disjoint firstBlock secondBlock :=
    localBlocks_pairwiseDisjoint G x hfirst_mem hsecond_mem hne
  have hunion : firstBlock ∪ secondBlock = G.neighborFinset x := by
    have hbi := localBlocks_biUnion G x
    rw [hpair] at hbi
    simpa only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq] using hbi
  have htouch : ∀ w ∈ distTwo G x, (firstBlock.filter (G.Adj w)).Nonempty := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hwx, hxw, hcomm_ne⟩
    have hcomm_eq : commonNeighbors G x w =
        firstBlock.filter (G.Adj w) ∪ secondBlock.filter (G.Adj w) := by
      ext u
      simp only [mem_commonNeighbors, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxu, hwu⟩
        have hu_mem : u ∈ firstBlock ∪ secondBlock := by
          rw [hunion]; exact (SimpleGraph.mem_neighborFinset G x u).mpr hxu
        rcases Finset.mem_union.mp hu_mem with hFirst | hSecond
        · exact Or.inl ⟨hFirst, hwu⟩
        · exact Or.inr ⟨hSecond, hwu⟩
      · rintro (⟨hFirst, hwu⟩ | ⟨hSecond, hwu⟩)
        · exact ⟨(SimpleGraph.mem_neighborFinset G x u).mp
            (localBlocks_subset_neighborFinset hfirst_mem hFirst), hwu⟩
        · exact ⟨(SimpleGraph.mem_neighborFinset G x u).mp
            (localBlocks_subset_neighborFinset hsecond_mem hSecond), hwu⟩
    have hdisj_f : Disjoint (firstBlock.filter (G.Adj w)) (secondBlock.filter (G.Adj w)) :=
      hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard_sum : (commonNeighbors G x w).card =
        (firstBlock.filter (G.Adj w)).card + (secondBlock.filter (G.Adj w)).card := by
      rw [hcomm_eq, Finset.card_union_of_disjoint hdisj_f]
    have hcomm_even : Even (commonNeighbors G x w).card := hflat.1 x w hwx.symm
    have hcomm_pos : 0 < (commonNeighbors G x w).card := Finset.card_pos.mpr hcomm_ne
    have hsecond_par := hflat.localBlocks_touch_zero_or_odd hwx hxw hsecond_mem
    by_contra hnot_ne
    rw [Finset.not_nonempty_iff_eq_empty] at hnot_ne
    rw [hnot_ne, Finset.card_empty, zero_add] at hcard_sum
    rw [← hcard_sum] at hsecond_par
    rcases hsecond_par with hZero | hodd
    · omega
    · exact not_odd_of_even_nat hcomm_even hodd
  exact (hflat.even_card_of_all_distTwo_touch_block hconn heul hfirst_mem htouch).2.2

/-- Every vertex in a connected odd-order flat co-Eulerian graph of order at least three has at
least four canonical local blocks. -/
theorem IsFlatCoEulerian.four_le_localBlockCount_of_odd_card
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hflat : IsFlatCoEulerian G)
    (hodd : Odd (Fintype.card V)) (hcard : 3 ≤ Fintype.card V) (x : V) :
    4 ≤ localBlockCount G x := by
  obtain ⟨r, hreg, hr_pos⟩ := hflat.exists_regular_degree hconn (by omega)
  have heul : IsEulerian G :=
    (hflat.odd_order_eulerian_and_four_dvd hconn hodd hcard hreg).1
  have heven_cnt : Even (localBlockCount G x) := hflat.even_localBlockCount (heul x)
  have hpos : 0 < localBlockCount G x := by
    have hdeg_pos : 0 < (G.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
      omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg_pos
    exact Finset.card_pos.mpr ⟨localBlock G x u, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩
  have hne_two : localBlockCount G x ≠ 2 := fun htwo =>
    not_odd_of_even_nat (hflat.even_card_of_two_localBlocks hconn heul htwo) hodd
  rcases heven_cnt with ⟨k, hk⟩
  omega

end LocalBlocks

end FlatCoEulerianGraphs
