import CombUnipotent.Analysis.OpenCellCompactWalMajorant
import CombUnipotent.Theory.SiegelSplit
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinarySplit

/-!
# The minimal parabolic for any split Siegel plane

There is no prescribed source or doubled block in this construction.
The conjugating element belongs to the given compact group on the cover.
-/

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

include D in
theorem rank : maximal R := by
  have hz := (SiegelSeed.split_iff_no_zero_weights R.native.matched).mp
    (SiegelSeed.split_iff_frame.mpr ⟨D⟩)
  have hb := R.sig.weight_bound
  unfold maximal
  unfold Signature.zeroWeights at hz
  omega

theorem standard_plane (hz : R.sig.zeroWeights = 0) :
    (OscillatorChoice.Rallis.Split.frame (NativePlane.H R) hz).X = X₀ R := by
  ext x
  change x ∈ Module.End.eigenspace ((NativePlane.H R).scale 1) (Real.exp 1 : ℂ) ↔ x ∈ plus (NativePlane.H R)
  rw [Module.End.mem_eigenspace_iff]
  exact ⟨of_eigen (NativePlane.H R) x,fun h ↦ eigen (NativePlane.H R) h⟩

structure Alignment where
  u : R.native.K
  equiv : D.X ≃ₗ[ℂ] X₀ R
  moves : ∀ x, (equiv x).val = rep R u x.val

theorem align : Nonempty (Alignment D) := by
  have hz := (SiegelSeed.split_iff_no_zero_weights R.native.matched).mp
    (SiegelSeed.split_iff_frame.mpr ⟨D⟩)
  have h := (OscillatorChoice.Rallis.Split.frame (NativePlane.H R) hz).maximal
  rw [standard_plane hz] at h
  obtain ⟨u,hu,_⟩ := SiegelSeed.compact_conjugate (R := R) D.maximal h
  have hm (x : D.X) : rep R u x.val ∈ X₀ R := by
    rw [← hu]
    exact ⟨x,x.prop,rfl⟩
  let f := ((rep R u).comp D.X.subtype).codRestrict (X₀ R) hm
  have hi : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext ((SiegelSeed.rep R u).val.injective (congrArg Subtype.val hxy))
  have hs : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rw [← hu] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨⟨y,hy⟩,rfl⟩
  exact ⟨u,LinearEquiv.ofBijective f ⟨hi,hs⟩,fun _ ↦ rfl⟩

end SplitPlane
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
