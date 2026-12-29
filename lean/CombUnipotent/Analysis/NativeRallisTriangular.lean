import CombUnipotent.Analysis.NativeRallisSplitPlane

/-! # The determinant of a triangular factor on the original plane -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit RootDensity BMSZ.Analysis.Positive
open MeasureTheory QuotientDual Topology
open OpenCell OpenCell.Compact OpenCell.Compact.Wallach OpenCell.Induction
open BMSZ.Analysis.Polar.Lie
open scoped Classical ENNReal
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace SplitPlane
open NativePlane
variable {R : ClassicalGroup} (D : SiegelSeed.Frame R.space)

namespace Alignment
variable {D} (r : Alignment D)

theorem back (x : R.V) (hx : x ∈ X₀ R) : rep R (r.u : R.G)⁻¹ x ∈ D.X := by
  obtain ⟨y,hy⟩ := r.equiv.surjective (⟨x,hx⟩ : X₀ R)
  have he : x = rep R r.u y.val := (congrArg Subtype.val hy).symm.trans (r.moves y)
  rw [he,← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  exact y.prop

variable {g : R.G} {b : R.native.model.triangular} (hg : R.native.cover.proj g = b)
include hg in
theorem conjugate : SiegelSeed.Keeps D.X (SiegelSeed.rep R ((r.u : R.G)⁻¹ * g * r.u)) := by
  intro x hx
  change rep R ((r.u : R.G)⁻¹ * g * r.u) x ∈ D.X
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  apply r.back
  have hv : rep R r.u x ∈ X₀ R := by
    rw [← show (r.equiv ⟨x,hx⟩).val = rep R r.u x from r.moves _]
    exact (r.equiv ⟨x,hx⟩).prop
  have he : rep R g = op R.matrix b := congrArg (op R.matrix) hg
  rw [he]
  exact preserve R.matrix (NativePlane.H R) R.native.native b _ hv

include hg in
theorem triangular_det :
    LinearMap.det (D.block (r.conjugate hg)) =
      (Real.exp (R.sig.kind.mult * ∑ i, (minimal R).H b i) : ℂ) := by
  let L := D.block (r.conjugate hg)
  have e : r.equiv.conj L =
      (op R.matrix b).restrict (preserve R.matrix (NativePlane.H R) R.native.native b) := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := r.equiv.surjective y
    apply Subtype.ext
    change (r.equiv (L (r.equiv.symm (r.equiv x)))).val = op R.matrix b (r.equiv x).val
    rw [LinearEquiv.symm_apply_apply,r.moves,r.moves]
    have he : op R.matrix b = rep R g := congrArg (op R.matrix) hg.symm
    rw [he,show (L x).val = rep R ((r.u:R.G)⁻¹*g*r.u) x.val from rfl,
      ← mul_apply_eq_comp,← map_mul,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      map_mul,mul_apply_eq_comp]
  exact (LinearMap.det_conj L r.equiv).symm.trans
    ((congrArg LinearMap.det e).trans (character R.matrix (NativePlane.H R) R.native.native b))

end Alignment
end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
