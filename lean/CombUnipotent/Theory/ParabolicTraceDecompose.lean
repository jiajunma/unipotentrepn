import CombUnipotent.Theory.ParabolicTraceModel

/-! # The two Haar decompositions of the normalized kernel -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

namespace Normalized
variable {c : Chart p} {X : Action M} {Y : Action G} (v : Normalized c X Y)
variable [IsTopologicalGroup G] [BorelSpace G]
  {f : p.target.test} (hf : Continuous f.val) (hs : HasCompactSupport f.val)
include hf hs

theorem target_integral (y : Y.V) (k : p.K) (L : X.V →L[ℂ] ℂ) :
    (∫ g, f.val g * L (v.ev k.val (Y.act g y)) ∂c.dg) =
      ∫ t : p.K, v.kernel f k t (v.ev t.val y) L ∂c.dk := by
  let _ := c.toMeasures.haarG
  let F (g : G) := f.val (k.val⁻¹ * g) * L (v.ev g y)
  have hv : Continuous (fun g ↦ L (v.ev g y)) :=
    L.continuous.comp (v.joint.comp (continuous_const.prodMk continuous_id))
  have hc : Continuous F := (hf.comp (continuous_const.mul continuous_id)).mul hv
  have ht : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hs.isCompact.image (continuous_const.mul continuous_id :
        Continuous (fun g : G ↦ k.val*g)))
    intro g hg
    exact ⟨_,subset_tsupport f.val (left_ne_zero_of_mul hg),mul_inv_cancel_left _ _⟩
  calc
    _ = (∫ g, F (k.val*g) ∂c.dg) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun g ↦ by simp only [v.right,F,inv_mul_cancel_left]
    _ = (∫ g, F g ∂c.dg) := integral_mul_left_eq_self F _
    _ = _ := by
      rw [c.decompose F hc ht]
      apply integral_congr_ae
      refine Eventually.of_forall fun t ↦ ?_
      unfold kernel
      apply integral_congr_ae
      exact Eventually.of_forall fun a ↦ by simp only [F,v.cov,mul_assoc]

omit [BorelSpace G] in
theorem split_kernel (k t : p.K) (x : X.V) (L : X.V →L[ℂ] ℂ) :
    v.kernel f k t x L = ∫ l, ∫ n : p.N, f.val (k.val⁻¹ * p.embed l * n.val * t.val) *
        ((Real.sqrt (p.modulus l) : ℂ) * L (X.act l x)) ∂c.dn ∂c.dm := by
  let F (a : c.P) := f.val (k.val⁻¹ * a.val * t.val) * L (v.W a x)
  have he := Column.entry_proper c.closed k.val t.val
  have hc : Continuous F := (hf.comp he.continuous).mul (L.continuous.comp (v.strong x))
  have ht : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (he.isCompact_preimage hs.isCompact)
    exact fun _ ha ↦ subset_tsupport f.val (left_ne_zero_of_mul ha)
  apply (c.split F hc ht).trans
  simp only [F,v.weighted,map_smul,smul_eq_mul,mul_assoc]

end Normalized

end BMSZ.Theory.CharacterSpace.Parabolic
