import CombUnipotent.Theory.SiegelSplitPlane
import CombUnipotent.Theory.SiegelGraphFrame
import CombUnipotent.Analysis.NativeRallisDilationModel

/-! # The compact estimate for the split basis of the actual Siegel plane -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

def axes : ((ι → ℂ) × (ι → ℂ)) ≃ₗ[ℂ] R.V :=
  (e.prodCongr e).trans (nativeFrame u.frame.native).coordinates

omit [Fintype ι] [DecidableEq ι] in
theorem axes_apply (x y) :
    axes e (x,y) = (e x).val + R.space.L (e y).val := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem axes_zero (x) : axes e (x,0) = (e x).val := by
  rw [axes_apply,map_zero]
  simp

def realAxes :
    ((ι → ℂ) × (ι → ℂ)) ≃L[ℝ] (u.first.Y × u.second.Y) :=
  (((axes e).restrictScalars ℝ).trans u.sum).toContinuousLinearEquiv

abbrev action (u : F.Coordinates k) := NativeCoordinates.action (S := R) u.sum

omit [DecidableEq ι] in
theorem realAxes_apply (x) : realAxes e x = u.sum (axes e x) := rfl

omit [DecidableEq ι] in
theorem rep_on_plane (g : R.G) (x) :
    (realAxes e).symm (action (u := u) g (realAxes e (x,0))) =
      (axes e).symm ((rep R g).val (e x).val) := by
  apply (realAxes e).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,realAxes_apply,realAxes_apply,
    axes_zero,LinearEquiv.apply_symm_apply]
  exact u.C₃.action _ _

omit [Fintype ι] [DecidableEq ι] in
theorem plane_iff (x : R.V) : x ∈ u.frame.native.X ↔ ((axes e).symm x).2 = 0 := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
    have h : axes e (y,0) = x := (axes_zero e y).trans (congrArg Subtype.val hy)
    rw [← h,LinearEquiv.symm_apply_apply]
  intro h
  have he := (axes e).apply_symm_apply x
  let y := ((axes e).symm x).1
  change axes e (y,((axes e).symm x).2) = x at he
  rw [h,axes_zero] at he
  exact he ▸ (e y).prop

omit [DecidableEq ι] in
theorem stabilizes_iff (g : R.G) :
    g ∈ u.frame.native.large ↔ offBlock (realAxes e) (action (u := u) g) = 0 := by
  rw [u.frame.native.parabolic]
  constructor
  · intro hg
    apply ContinuousLinearMap.ext
    intro x
    change ((realAxes e).symm (action (u := u) g (realAxes e (x,0)))).2 = 0
    rw [rep_on_plane]
    exact (plane_iff e _).mp (hg _ (e x).prop)
  intro hg x hx
  obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
  have he := DFunLike.congr_fun hg y
  change ((realAxes e).symm (action (u := u) g (realAxes e (y,0)))).2 = 0 at he
  rw [rep_on_plane,hy] at he
  exact (plane_iff e _).mpr he

def displacement (t : R.native.K) : ℝ :=
  ‖offBlock (realAxes e) (action (u := u) t.val⁻¹)‖

omit [DecidableEq ι] in
theorem regularity :
    Regular (u.frame.native.large.comap R.native.K.subtype) (displacement e) :=
  regular_block u.frame.native (realAxes e) (fun t ↦ stabilizes_iff e t.val)

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
