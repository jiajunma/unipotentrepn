import CombUnipotent.Analysis.NativeRallisDilationSplit

/-! # The matrix displacement of the actual Siegel plane -/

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

def graph : SiegelGraph.Frame u ι :=
  ⟨e, (LinearMap.fst ℂ _ _).comp (axes e).symm.toLinearMap,
    (LinearMap.snd ℂ _ _).comp (axes e).symm.toLinearMap⟩

def top (g : R.G) := (graph e).block (graph e).top g
def bottom (g : R.G) := (graph e).block (graph e).bottom g

theorem pair_apply (g : R.G) (x) :
    ((top e g).toLin' x, (bottom e g).toLin' x) =
      (axes e).symm ((rep R g⁻¹).val (e x).val) := by
  simp only [top,bottom,SiegelGraph.Frame.block,Matrix.toLin'_apply',LinearMap.mulVecLin_toMatrix']
  rfl

theorem top_one : top e 1 = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  have h := pair_apply e 1 x
  rw [inv_one,map_one,← axes_zero] at h
  change _ = (axes e).symm (axes e (x,0)) at h
  rw [LinearEquiv.symm_apply_apply] at h
  rw [Matrix.toLin'_apply' (1 : Matrix ι ι ℂ),Matrix.mulVecLin_one]
  exact congrArg Prod.fst h

def lin (M : Matrix ι ι ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  (M.toLin'.restrictScalars ℝ).toContinuousLinearMap

theorem bottom_lin (g : R.G) :
    lin (bottom e g) = offBlock (realAxes e) (action (u := u) g⁻¹) := by
  apply ContinuousLinearMap.ext
  intro x
  change (bottom e g).toLin' x =
    ((realAxes e).symm (action (u := u) g⁻¹ (realAxes e (x,0)))).2
  rw [rep_on_plane,← pair_apply]

theorem displacement_eq (z : R.native.K) :
    displacement e z = ‖lin (bottom e z.val)‖ := by rw [bottom_lin]; rfl

omit [DecidableEq ι] in
theorem displacement_zero (z : R.native.K) :
    displacement e z = 0 ↔ z.val ∈ u.frame.native.large := by
  unfold displacement
  rw [norm_eq_zero,← stabilizes_iff,inv_mem_iff]

theorem top_parabolic (p : u.frame.native.large) :
    top e p.val = (graph e).action p⁻¹ := by
  have h := (graph e).product (graph e).top p 1
  change top e (p.val * 1) = top e 1 * _ at h
  rwa [top_one,mul_one,one_mul] at h

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
