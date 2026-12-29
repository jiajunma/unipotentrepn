import CombUnipotent.Annihilator.ChamberDirection
import CombUnipotent.Annihilator.NegativeSpan
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Independence of the chosen negative vectors modulo the Borel -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem outside (a : R.positive) : R.negative a ∉ B.b := by
  intro h
  have hn := ((R.complete _).mp a.prop).1
  let b : R.positive := ⟨-a.val,(R.complete _).mpr ⟨neg_ne_zero.mpr hn,_,h,R.negative_root a⟩⟩
  obtain ⟨H,hH⟩ := R.positive_cartan
  have h' : 1 ≤ ((-a.val) H).re := hH b
  rw [LinearMap.neg_apply,Complex.neg_re] at h'
  linarith [hH a]

theorem distinct_negative (a : R.positive) (s : Finset R.positive) (g : R.positive → ℂ)
    (ha : a ∈ s) (he : ∑ j ∈ s, g j • R.negative j ∈ B.b) : g a = 0 := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    by_cases h : ∃ i ∈ s, i ≠ a
    · obtain ⟨i,hi,hne⟩ := h
      have hne' : (⇑i.val : B.h → ℂ) ≠ ⇑a.val :=
        fun e ↦ hne (Subtype.ext (LinearMap.ext fun X ↦ congrFun e X))
      obtain ⟨H,hH⟩ := Function.ne_iff.mp hne'
      let f (j : R.positive) := g j * (i.val H - j.val H)
      have hs : ∑ j ∈ s, f j • R.negative j ∈ B.b := by
        let T := (i.val H) • (1 : Module.End ℂ D.L) + LieAlgebra.ad ℂ D.L H.val
        have hx : T (∑ j ∈ s, g j • R.negative j) ∈ B.b :=
          B.b.add_mem (B.b.smul_mem _ he) (B.b.lie_mem' (B.le H.prop) he)
        rw [map_sum] at hx
        refine (show ∑ j ∈ s, f j • R.negative j =
            ∑ j ∈ s, T (g j • R.negative j) from ?_).symm ▸ hx
        apply Finset.sum_congr rfl
        intro j _
        rw [map_smul]
        change (g j * _) • _ = g j • (i.val H • R.negative j + ⁅H.val,R.negative j⁆)
        rw [(R.negative_root j).2,LinearMap.neg_apply,neg_smul,← sub_eq_add_neg,← sub_smul,
          mul_smul]
      have ht : ∑ j ∈ s.erase i, f j • R.negative j ∈ B.b := by
        rw [← Finset.sum_erase_add _ _ hi,show f i = 0 by simp [f],zero_smul,add_zero] at hs
        exact hs
      have hk := ih (s.erase i) (Finset.erase_ssubset hi) f
        (Finset.mem_erase.mpr ⟨hne.symm,ha⟩) ht
      exact (mul_eq_zero.mp hk).resolve_right (sub_ne_zero.mpr hH)
    rw [Finset.sum_eq_single_of_mem a ha (fun i hi hne ↦ (h ⟨i,hi,hne⟩).elim)] at he
    by_contra hn
    exact R.outside a ((B.b.toSubmodule.smul_mem_iff hn).mp he)

theorem negative_independent :
    LinearIndependent ℂ (B.b.toSubmodule.mkQ ∘ R.negative) := by
  apply linearIndependent_iff'.mpr
  intro s g hg a ha
  refine R.distinct_negative a s g ha ?_
  apply (Submodule.Quotient.mk_eq_zero B.b.toSubmodule).mp
  change B.b.toSubmodule.mkQ (∑ j ∈ s, g j • R.negative j) = 0
  simp only [map_sum,map_smul]
  exact hg

end Flag.Roots
end BMSZ.Counting.Continuation.AV
