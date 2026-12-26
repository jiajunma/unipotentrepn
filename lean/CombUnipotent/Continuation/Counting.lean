import CombUnipotent.Continuation.Cut

/-! # Theorem 5.3 and reduction to the left cell in Corollary 5.4 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable [Finite G] [Finite H] {L C : Type} [Fintype L] [Fintype C]
  {X B U W : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G}
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}

/-- The summand of (5.1) uses the actual stabilizer multiplicity. -/
def weight (S : Resolution G L) (φ : H →* G) (l : L) :=
  inducedMultiplicity φ 1 (S.action l)

omit [FiniteDimensional ℂ V] in
theorem eq_5_1 (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W) :
    Nat.card U = ∑ l with A l, S.mult τ l * weight S φ l := by
  rw [prop_5_1 τ φ e, S.induction]
  exact (sum_filter_of_ne fun l _ hn ↦ by
    by_contra h
    exact hn (by rw [D.prop_5_2 h,zero_mul])).symm

theorem thm_5_3_le (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W) :
    Nat.card U ≤ ∑ l with A l, S.mult ρ l * weight S φ l := by
  rw [eq_5_1 D e]
  exact sum_le_sum fun l _ ↦ Nat.mul_le_mul_right _ (D.mult_le l)

theorem thm_5_3 (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) :
    Nat.card U = ∑ l with A l, S.mult ρ l * weight S φ l := by
  rw [eq_5_1 D e]
  exact sum_congr rfl fun _ hl ↦ congrArg (· * _) (D.mult_eq h (mem_filter.mp hl).2)

/-- The right side of (3.23). -/
def Active (S : Resolution G L) (A : L → Prop) (φ : H →* G) (l : L) : Prop :=
  A l ∧ weight S φ l ≠ 0

/-- (3.24) is needed only on the chosen associated variety. -/
def Thin (S : Resolution G L) (A : L → Prop) (φ : H →* G) : Prop :=
  ∀ l, A l → weight S φ l ≤ 1

omit [Finite H] in
theorem collapse [Fintype {l // Active S A φ l}] (ht : Thin S A φ) (m : L → ℕ) :
    (∑ l with A l, m l * weight S φ l) = ∑ v : {l // Active S A φ l}, m v.val := by
  rw [← sum_subtype (univ.filter (Active S A φ)) (by simp) m]
  have hf : univ.filter (Active S A φ) ⊆ univ.filter A :=
    fun _ hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
  refine (sum_subset_zero_on_sdiff hf ?_ ?_).symm
  · intro l hl
    have hm := mem_sdiff.mp hl
    have ha := (mem_filter.mp hm.1).2
    have hz : weight S φ l = 0 := by
      by_contra hn
      exact hm.2 (mem_filter.mpr ⟨mem_univ _,ha,hn⟩)
    rw [hz,mul_zero]
  · intro l hl
    obtain ⟨ha,hn⟩ := (mem_filter.mp hl).2
    rw [show weight S φ l = 1 by have := ht l ha; omega,mul_one]

variable [Fintype {l // Active S A φ l}]

theorem cor_5_4_le (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (ht : Thin S A φ) :
    Nat.card U ≤ ∑ v : {l // Active S A φ l}, S.mult ρ v.val :=
  (thm_5_3_le D e).trans_eq (collapse ht _)

theorem cor_5_4 (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) (ht : Thin S A φ) :
    Nat.card U = ∑ v : {l // Active S A φ l}, S.mult ρ v.val :=
  (thm_5_3 D e h).trans (collapse ht _)

end BMSZ.Counting.Continuation
