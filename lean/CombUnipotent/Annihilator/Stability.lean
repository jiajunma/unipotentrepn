import CombUnipotent.Annihilator.Transfer

/-!
# From projective functors to stable basal cutoffs

Vanishing on a virtual difference need not imply vanishing on its factors.
Apply the tests twice to honest classes before passing to the group action.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Representation Wall
open scoped Classical

variable {G H I K V W : Type} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ H W} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W} {a : I → K} {D : Verma σ τ}

/-- A basal set stable on both sides in the highest weight module. -/
structure Closed (σ : Representation ℂ H W) (τ : Representation ℂ G W)
    (c : Basis K ℂ W) (S : Set K) : Prop where
  left : ∀ k ∈ S, ∀ y, reach σ c k y → y ∈ S
  right : ∀ g, ∀ x ∈ basal c S, τ g x ∈ basal c S

namespace Verma

variable (D : Verma σ τ) (ρ : Representation ℂ G V) (c : Basis K ℂ W)

/-- A nonzero group matrix entry is detected by some test. No assumption
on multiplicities or on the size of the ambient Weyl group is needed. -/
theorem witness {g : G} {x : V} {f : V →ₗ[ℂ] ℂ} (h : f (ρ g x) ≠ 0) :
    ∃ y, f (D.test ρ c y x) ≠ 0 := by
  by_contra! hn
  have hz : D.coefficient ρ f x = 0 := by
    apply c.repr.injective
    ext y
    rw [map_zero, zero_apply]
    exact (D.coordinate ρ c f x y).trans (hn y)
  apply h
  rw [← D.first_coefficient ρ f (ρ g x), IntertwiningMap.isIntertwining, hz, map_zero, map_zero]

end Verma

namespace Projectives

variable (T : Projectives D ρ b c a)
  {S : Set K} (hS : Closed σ τ c S)

theorem on_list (y : K) (l : List I) :
    D.test ρ c y (l.map b).sum = ((l.flatMap fun i ↦ T.terms y i).map b).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, T.formula y i, List.flatMap_cons,
      List.map_append, List.sum_append]

include T

/-- On a positive class, a zero test kills each composition factor. -/
theorem no_cancellation (y : K) {l : List I} (h : D.test ρ c y (l.map b).sum = 0)
    {j : I} (hj : j ∈ l) : D.test ρ c y (b j) = 0 := by
  rw [T.formula y j]
  suffices T.terms y j = [] by rw [this]; rfl
  by_contra hn
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hn
  have hp : k ∈ l.flatMap (fun i ↦ T.terms y i) :=
    List.mem_flatMap.mpr ⟨j,hj,hk⟩
  rw [T.on_list] at h
  have e := counted b (l.flatMap fun i ↦ T.terms y i) k
  rw [h,map_zero,zero_apply] at e
  exact (Nat.ne_of_gt (List.count_pos_iff.mpr hp)) (Nat.cast_eq_zero.mp e.symm)

include hS

/-- The output of any test on a selected simple has only selected factors. -/
theorem factors {i : I} (hi : a i ∈ S) (y : K) {j : I}
    (hj : j ∈ T.terms y i) : a j ∈ S := by
  by_contra hn
  have hz : D.test ρ c (a j) (D.test ρ c y (b i)) = 0 := by
    apply b.repr.injective
    ext k
    rw [map_zero, zero_apply]
    change b.coord k _ = _
    rw [← D.coordinate]
    have hs : D.coefficient ρ (b.coord k) (D.test ρ c y (b i)) ∈ basal c S := by
      rw [D.test_apply, map_sum]
      refine Submodule.sum_mem _ fun g _ ↦ ?_
      rw [map_smul, IntertwiningMap.isIntertwining]
      exact Submodule.smul_mem _ _ (hS.right g _ (T.maps hS.left _ _ (basic b hi)))
    by_contra he
    exact hn ((in_basal _ _ _).mp hs _ he)
  rw [T.formula y i] at hz
  exact T.detects j (T.no_cancellation _ hz hj)

/-- Counting 4.8 without a choice of a wall or a tensor formula at that wall. -/
theorem stable (g : G) : ∀ x ∈ basal b (a ⁻¹' S), ρ g x ∈ basal b (a ⁻¹' S) := by
  refine basis_stable fun i hi j he ↦ ?_
  obtain ⟨y,hy⟩ := D.witness ρ c (g := g) (x := b i) (f := b.coord j) he
  rw [Basis.coord_apply,T.formula y i,counted,Nat.cast_ne_zero,
    ← Nat.pos_iff_ne_zero, List.count_pos_iff] at hy
  exact T.factors hS hi y hy

/-- Simultaneous embedding for all two-sided basal cutoffs. -/
def restrict [Finite I] :
    Copies (ρ.subrepresentation (basal b (a ⁻¹' S)) (T.stable hS))
      (τ.subrepresentation (basal c S) hS.right) :=
  (D.copies ρ b).sub _ _ (T.stable hS) hS.right fun i ↦ T.maps hS.left (b.coord i)

end Projectives

end BMSZ.Counting.Continuation.AV
