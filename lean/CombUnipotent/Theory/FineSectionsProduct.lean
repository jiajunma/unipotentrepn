import CombUnipotent.Theory.FineSectionsLinear
import CombUnipotent.Analysis.OpenCellCompactCanonicalFlag

/-! # Regularity of the lifted scalar function in parabolic coordinates -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    {Q : Subgroup G} {i : K →* G} {c : Q →* ℂ}

open ContDiff

private def scalar (c : Q →* ℂ) : Q →* (ℂ →L[ℝ] ℂ) where
  toFun q := c q • ContinuousLinearMap.id ℝ ℂ
  map_one' := by rw [map_one,one_smul]; rfl
  map_mul' q r := by
    apply ContinuousLinearMap.ext
    intro x
    change c (q*r) * x = c q * (c r*x)
    rw [map_mul,mul_assoc]

omit [IsTopologicalGroup G] in
private theorem scalar_diff (hc : Continuous c) {d : ℝ → Q} (hd : Direction d) :
    ∃ z, HasDerivAt (fun t ↦ c (d t)) z 0 := by
  have h : Continuous (scalar c) := hc.smul continuous_const
  have he : ContDiff ℝ ∞ (fun t ↦ scalar c (d t) 1) :=
    (OneParam.smooth _ h hd).clm_apply contDiff_const
  have hq : (fun t ↦ scalar c (d t) 1) = (fun t ↦ c (d t)) := by
    funext t
    exact mul_one _
  rw [hq] at he
  exact ⟨_,(he.differentiable (by simp) 0).hasDerivAt⟩

omit [IsTopologicalGroup G] in
/-- The character times a right finite function is smooth on the product.
The product group itself need not be compact. -/
theorem product_order (hc : Continuous c) {f : C(K,ℂ)} (hf : RightFinite f)
    (n : ℕ) (v : orbit f) :
    Extension.order {d | Direction d} (fun u : Q × K ↦ c u.1 * v.val u.2) n := by
  induction n generalizing v with
  | zero => exact (hc.comp continuous_fst).mul (v.val.continuous.comp continuous_snd)
  | succ n ih =>
    refine ⟨(hc.comp continuous_fst).mul (v.val.continuous.comp continuous_snd),?_⟩
    intro d hd
    change Direction d at hd
    have h₁ : Direction (fun t ↦ (d t).1) :=
      ⟨hd.cont.fst,congrArg Prod.fst hd.zero,fun s t ↦ congrArg Prod.fst (hd.add s t)⟩
    have h₂ : Direction (fun t ↦ (d t).2) :=
      ⟨hd.cont.snd,congrArg Prod.snd hd.zero,fun s t ↦ congrArg Prod.snd (hd.add s t)⟩
    obtain ⟨z,hz⟩ := scalar_diff hc h₁
    obtain ⟨w,hw⟩ := derivative hf v h₂
    refine ⟨_,ih (z • v + w),?_⟩
    intro x
    have h := (hz.const_mul (c x.1)).mul (hw x.2)
    change HasDerivAt (fun t ↦ c (x.1 * (d t).1) * v.val (x.2 * (d t).2))
      (c x.1 * (z * v.val x.2 + w.val x.2)) 0
    simp only [hd.zero,Prod.fst_one,Prod.snd_one,mul_one,map_one] at h
    simp only [map_mul,mul_add,← mul_assoc]
    exact h

end BMSZ.Theory.FineSections
