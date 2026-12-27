import CombUnipotent.Analysis.OpenCellCompactSiegelAssemble

/-! # The open set of all Siegel coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)

def topUnit (p : P) : (U →L[ℝ] U)ˣ :=
  ⟨S.top p,S.top p⁻¹,by rw [← S.top_mul,mul_inv_cancel,S.top_one],
    by rw [← S.top_mul,inv_mul_cancel,S.top_one]⟩

def decode (z : D.levi × D.rad) :=
  assemble z.1.val (adjoint (Ring.inverse z.1.val)) z.2.val

theorem decode_coord (p : P) : decode (S.coord p) = S.T p := by
  have hi : Ring.inverse (S.top p) = S.top p⁻¹ := Ring.inverse_unit (S.topUnit p)
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  change assemble (S.top p) (adjoint (Ring.inverse (S.top p))) (S.Y p).val _ = _
  rw [hi,← S.low_eq,assemble_apply,S.pair,S.off_eq]
  rfl

theorem range_coord : Set.range S.coord = {z | IsUnit z.1.val} := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨S.topUnit p,rfl⟩
  · intro hu
    let C := Ring.inverse z.1.val
    have hc : z.1.val*C = 1 := Ring.mul_inverse_cancel _ hu
    have hd : C*z.1.val = 1 := Ring.inverse_mul_cancel _ hu
    obtain ⟨p,hp⟩ := (S.image _).mpr (D.assembled _ C z.2 z.1.prop hc hd)
    have ht : S.top p = z.1.val := by
      apply ContinuousLinearMap.ext
      intro x
      have hx := S.first p x
      rw [hp,assemble_apply] at hx
      simpa using (Prod.mk.inj hx.symm).1
    have ho : S.off p = z.2.val * adjoint C := by
      apply ContinuousLinearMap.ext
      intro x
      have hx := S.second p x
      rw [hp,assemble_apply] at hx
      simpa only [map_zero,zero_add,mul_def,comp_apply] using (Prod.mk.inj hx.symm).1
    refine ⟨p,Prod.ext (Subtype.ext ht) (Subtype.ext ?_)⟩
    change S.off p * adjoint (S.top p) = z.2.val
    rw [ht,ho,mul_assoc,← adj_mul,hc,adjoint_one,mul_one]

theorem open_range : IsOpen (Set.range S.coord) := by
  rw [S.range_coord]
  exact Units.isOpen.preimage (continuous_subtypeVal.comp continuous_fst)

end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
