import CombUnipotent.Analysis.IntegralCycleFamilyHeightAxis

/-! # Realize every absolute Cartan coordinate by an expanding unit vector -/

noncomputable section

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.NativeCoordinates
open Symplectic.RadialGrowth OpenCell.Induction
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open scoped InnerProductSpace

variable {S : ClassicalGroup} (M : Metric S)

theorem expanding (g : S.G) (i : Fin S.sig.rank) :
    ∃ v : M.Y, v ≠ 0 ∧
    ‖matrix (S := S) M.e g v‖ = Real.exp |S.native.coord g i| * ‖v‖ := by
  obtain ⟨d⟩ := S.native.defining.data.factor g
  have hc : 0 < S.sig.copies := by
    unfold RootDensity.Signature.copies
    cases S.sig.kind <;> decide
  obtain ⟨j,hj⟩ := expanding_slot d.spec hc i
  let x : S.V := d.diag.b j
  have hx : x ≠ 0 := d.diag.b.ne_zero j
  refine ⟨M.e x, (map_ne_zero_iff M.e M.e.injective).mpr hx, ?_⟩
  rw [matrix_apply,d.eq]
  change ‖M.e (d.k.val (d.p.val x))‖ = _
  refine (compact_norm M d.compact (d.p.val x)).trans ?_
  erw [show d.p.val x = (d.diag.d j : ℂ) • x from d.diag.eigen j,
      hj,Complex.coe_smul,map_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]

theorem expands :
    Expands (S.native.haar S.dg).cartan (matrix (S := S) M.e) := by
  intro g i
  obtain ⟨x,hx,he⟩ := expanding M g i
  refine ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx, ?_⟩
  change ‖matrix M.e g _‖ = Real.exp |S.native.coord g i|
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),he,
    mul_left_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),mul_one]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.NativeCoordinates
