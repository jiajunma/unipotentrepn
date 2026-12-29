import CombUnipotent.Continuation.RetainedWeight

/-! # The support bound when the weighted upper bound may be strict

Specialization sees the continuation module with support. Passing to
the full module can introduce extra copies. We keep track of these
copies before deciding whether dropping multiplicities is justified.
None of these comparisons assumes Conjecture 4.14.
-/

noncomputable section
namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl JInduction
open scoped Classical TensorProduct

variable {G H L C V X B U W : Type} [Group G] [Group H]
  [Finite G] [Finite H] [Fintype L] [Fintype C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G} {T : Finset L}
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
  (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)

/-- Independent statement of the criterion in reply 06, using Hom
dimensions and the stabilizer multiplicity of the trivial character. -/
def supportCriterionSpec {G H L C V X B U W : Type} [Group G] [Group H]
    [Finite G] [Finite H] [Fintype L] [Fintype C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
    {S : Resolution G L} {A : L → Prop} {φ : H →* G} {T : Finset L}
    {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
    (_ : Cut S A C ρ τ) (_ : Evaluation (τ.comp φ) B U W)
    (_ : ∀ i ∈ T, S.mult ρ i ≠ 0 → A i ∧ inducedMultiplicity φ 1 (S.action i) ≠ 0) :
    Prop :=
  let m := fun i ↦ finrank ℂ ((S.action i).IntertwiningMap ρ)
  let n := fun i ↦ finrank ℂ ((S.action i).IntertwiningMap τ)
  let d := fun i ↦ inducedMultiplicity φ 1 (S.action i)
  Nat.card U ≤ (∑ i ∈ T, m i) ↔
    (∑ i ∈ T, m i * (d i - 1)) + (∑ i ∈ univ.filter A \ T, m i * d i) ≤
      ∑ i with A i, (m i - n i) * d i

include D e

theorem cutoff_difference :
    Nat.card U + (∑ l with A l, (S.mult ρ l - S.mult τ l) * weight S φ l) =
      ∑ l with A l, S.mult ρ l * weight S φ l := by
  rw [eq_5_1 D e, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← add_mul, Nat.add_sub_of_le (D.mult_le l)]

/-- Equality for this specialization only tests labels with nonzero
stabilizer invariants in the allowed set. -/
theorem weighted_exact_iff :
    Nat.card U = (∑ l with A l, S.mult ρ l * weight S φ l) ↔
      ∀ l, Active S A φ l → S.mult τ l = S.mult ρ l := by
  constructor
  · intro he l hl
    have h := cutoff_difference D e
    have ht := single_le_sum (f := fun v ↦ (S.mult ρ v - S.mult τ v) * weight S φ v)
      (fun _ _ ↦ Nat.zero_le _) (mem_filter.mpr ⟨mem_univ l,hl.1⟩)
    have hzero := Nat.add_left_cancel (h.trans (he.symm.trans (Nat.add_zero _).symm))
    have hz : (S.mult ρ l - S.mult τ l) * weight S φ l = 0 :=
      Nat.eq_zero_of_le_zero (ht.trans hzero.le)
    exact le_antisymm (D.mult_le l) (Nat.sub_eq_zero_iff_le.mp
      ((mul_eq_zero.mp hz).resolve_right hl.2))
  · intro he
    rw [eq_5_1 D e]
    refine sum_congr rfl fun l hl ↦ ?_
    by_cases hw : weight S φ l = 0
    · rw [hw,mul_zero,mul_zero]
    rw [he l ⟨(mem_filter.mp hl).2,hw⟩]

theorem retained_balance (hr : Retained S A φ T (S.mult ρ)) :
    Nat.card U + (∑ l with A l, (S.mult ρ l - S.mult τ l) * weight S φ l) =
      (∑ l ∈ T, S.mult ρ l) + (∑ l ∈ T, S.mult ρ l * (weight S φ l - 1)) +
        ∑ l ∈ univ.filter A \ T, S.mult ρ l * weight S φ l :=
  (cutoff_difference D e).trans (retained_split hr)

/-- The two losses need only be covered by the extra multiplicities
introduced on passing to the full continuation module. -/
theorem retained_upper_iff (hr : Retained S A φ T (S.mult ρ)) :
    Nat.card U ≤ (∑ l ∈ T, S.mult ρ l) ↔
      (∑ l ∈ T, S.mult ρ l * (weight S φ l - 1)) +
        (∑ l ∈ univ.filter A \ T, S.mult ρ l * weight S φ l) ≤
      ∑ l with A l, (S.mult ρ l - S.mult τ l) * weight S φ l := by
  have h := retained_balance D e hr
  omega

theorem retained_diagonal_gap [Fintype {l // Active S A φ l}]
    (hr : Retained S A φ T (S.mult ρ)) {l : L} (ha : A l) (hm : S.mult ρ l ≠ 0)
    (P : Test) (χ : P.W →* ℂ) (hq : ∀ g, χ g * χ g = 1)
    (ht : (standard S φ l).SameTrace (P.signTwist χ).diagonal) :
    (∑ v ∈ T, S.mult ρ v) + ((inducedMultiplicity P.φ (χ.comp P.φ) P.action) ^ 2 - 1) ≤
      Nat.card U + (∑ v with A v, (S.mult ρ v - S.mult τ v) * weight S φ v) := by
  have he : weight S φ l = (inducedMultiplicity P.φ (χ.comp P.φ) P.action) ^ 2 :=
    ht.eq.trans (P.diagonal_sign_mult χ hq)
  rw [cutoff_difference D e, weighted_split, ← he]
  refine Nat.add_le_add (retained_le_active hr) ?_
  by_cases hn : weight S φ l = 0
  · rw [hn]
    exact Nat.zero_le _
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm))
    (supportLoss_ge (S.mult ρ) (l := l) ⟨ha,hn⟩)

/-- A sufficient condition involving only the labels actually used by
the specialization. Extra labels in T are harmless for an upper bound. -/
theorem retained_upper_of_coverage
    (hc : ∀ l, Active S A φ l → S.mult τ l ≠ 0 → l ∈ T ∧ weight S φ l = 1) :
    Nat.card U ≤ ∑ l ∈ T, S.mult ρ l := by
  rw [eq_5_1 D e]
  let I := univ.filter A ∩ T
  have h : (∑ l with A l, S.mult τ l * weight S φ l) =
      ∑ l ∈ I, S.mult τ l * weight S φ l := by
    symm
    apply sum_subset (show I ⊆ univ.filter A from inter_subset_left)
    intro l hl hn
    by_contra hne
    obtain ⟨hm,hw⟩ := mul_ne_zero_iff.mp hne
    exact hn (mem_inter.mpr ⟨hl,(hc l ⟨(mem_filter.mp hl).2,hw⟩ hm).1⟩)
  rw [h]
  refine le_trans (b := ∑ l ∈ I, S.mult ρ l) (sum_le_sum ?_)
    (sum_le_sum_of_subset inter_subset_right)
  intro l hl
  by_cases hz : S.mult τ l * weight S φ l = 0
  · rw [hz]
    exact Nat.zero_le _
  obtain ⟨hm,hw⟩ := mul_ne_zero_iff.mp hz
  rw [(hc l ⟨(mem_filter.mp (mem_inter.mp hl).1).2,hw⟩ hm).2,mul_one]
  exact D.mult_le l

end BMSZ.Counting.Continuation
