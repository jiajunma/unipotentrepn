import CombUnipotent.Continuation.Counting

/-! # The error made by dropping stabilizer multiplicities

The unweighted upper bound in Counting, Corollaries 2.2 and 5.4, needs a
multiplicity hypothesis. Under the equality hypothesis of Theorem 5.3,
the exact criterion for a fixed continuation module only concerns labels
which occur in it. This is weaker than requiring Thin on the entire cutoff.
-/

noncomputable section

namespace BMSZ.Counting.Continuation

open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L : Type} [Group G] [Group H] [Finite G] [Fintype L]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G}
  [Fintype {l // Active S A φ l}]

/-- Multiplicity lost on replacing the truncated character by its support. -/
def supportLoss (S : Resolution G L) (A : L → Prop) (φ : H →* G)
    [Fintype {l // Active S A φ l}] (m : L → ℕ) : ℕ :=
  ∑ l : {l // Active S A φ l}, m l.val * (weight S φ l.val - 1)

theorem weighted_split (m : L → ℕ) :
    (∑ l with A l, m l * weight S φ l) =
      (∑ l : {l // Active S A φ l}, m l.val) + supportLoss S A φ m := by
  rw [supportLoss, ← sum_add_distrib]
  let f := fun l ↦ m l + m l * (weight S φ l - 1)
  rw [← sum_subtype (univ.filter (Active S A φ)) (by simp) f]
  have sub : univ.filter (Active S A φ) ⊆ univ.filter A :=
    fun _ hl ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.1⟩
  refine (sum_subset_zero_on_sdiff sub ?_ ?_).symm
  · intro l hl
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hl
    have he : weight S φ l = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2,h⟩)
    rw [he,mul_zero]
  · intro l hl
    have hn := (mem_filter.mp hl).2.2
    have he : 1 + (weight S φ l - 1) = weight S φ l := by omega
    simpa only [f,mul_add,mul_one] using congrArg (m l * ·) he

theorem supportLoss_ge (m : L → ℕ) {l : L} (hl : Active S A φ l) :
    m l * (weight S φ l - 1) ≤ supportLoss S A φ m := by
  unfold supportLoss
  exact single_le_sum (f := fun v : {l // Active S A φ l} ↦
    m v.val * (weight S φ v.val - 1)) (fun _ _ ↦ Nat.zero_le _) (mem_univ ⟨l,hl⟩)

theorem supportLoss_zero_iff (m : L → ℕ) :
    supportLoss S A φ m = 0 ↔
      ∀ l, Active S A φ l → m l ≠ 0 → weight S φ l = 1 := by
  constructor
  · intro he l hl hm
    have h := supportLoss_ge m hl
    rw [he] at h
    have hsub := (mul_eq_zero.mp (Nat.eq_zero_of_le_zero h)).resolve_left hm
    have hn := hl.2
    omega
  · intro h
    apply sum_eq_zero
    intro v _
    by_cases hv : m v.val = 0
    · rw [hv, zero_mul]
    · rw [h _ v.prop hv, Nat.sub_self, mul_zero]

variable [Finite H] {C V X B U W : Type} [Fintype C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}

theorem count_with_supportLoss (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) :
    Nat.card U = (∑ v : {l // Active S A φ l}, S.mult ρ v.val) +
      supportLoss S A φ (S.mult ρ) :=
  (thm_5_3 D e h).trans (weighted_split _)

/-- For this comparison the weighted equality is essential. -/
theorem support_bound_iff (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) :
    Nat.card U ≤ (∑ v : {l // Active S A φ l}, S.mult ρ v.val) ↔
      ∀ l, Active S A φ l → S.mult ρ l ≠ 0 → weight S φ l = 1 := by
  rw [count_with_supportLoss D e h, ← supportLoss_zero_iff]
  omega

theorem support_bound_fails (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)
    (h : D.Compatible) {l : L} (ha : A l) (hm : S.mult ρ l ≠ 0)
    (hw : 1 < weight S φ l) :
    (∑ v : {l // Active S A φ l}, S.mult ρ v.val) < Nat.card U := by
  apply lt_of_not_ge
  intro hle
  have he := (support_bound_iff D e h).mp hle l ⟨ha, by omega⟩ hm
  omega

end BMSZ.Counting.Continuation
