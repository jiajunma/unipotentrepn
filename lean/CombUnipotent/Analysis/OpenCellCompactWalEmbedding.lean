import CombUnipotent.Analysis.OpenCellCompactWalPositive

/-! # Embedding the inducing plane into a standard null subspace -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativePlane
variable {C C' C₀} (p : NativePlane C C' C₀ F k m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

open BMSZ.Analysis.Polar.Lie
open OpenCell.Compact.Wallach

variable (e : p.X ≃ₗ[ℂ] X₀ R) (he : ∀ x, e (p.J x) = J₀ R (e x))

abbrev hyper := p.forms.ambient p.space (p.splitCoordinates.middle p.space p.form)

def into : ↥(hilbertPlane p.Y).range →ₗ[ℝ] WithLp 2 (D × D') :=
  (enc C₀).toLinearMap.comp
    ((((X₀ R).subtype.comp e.toLinearMap).restrictScalars ℝ).comp p.E.symm.toLinearMap)

theorem into_apply (x) : p.into e (p.E x) = enc C₀ (e x) := by
  change enc C₀ (e (p.E.symm (p.E x))) = _
  rw [p.E.symm_apply_apply]

theorem into_injective : Function.Injective (p.into e) := by
  intro x y hx
  exact p.E.symm.injective (e.injective (Subtype.ext ((enc C₀).injective hx)))

theorem into_null (x y) : p.hyper.form (p.into e x) (p.into e y) = 0 := by
  obtain ⟨x,rfl⟩ := p.E.surjective x
  obtain ⟨y,rfl⟩ := p.E.surjective y
  rw [p.into_apply,p.into_apply]
  unfold hyper
  rw [p.forms.ambient_form p.space _ p.form]
  change C'.realForm (C₀.e (e x)).2 (C₀.e (e y)).2 -
    C.realForm (C₀.e (e x)).1 (C₀.e (e y)).1 = 0
  rw [p.ambient,Wallach.null _ (e x).prop (J_stable _ (e y).prop),Complex.zero_re]

include he in
theorem into_generator (i : Bool) (x) :
    p.into e (p.forms.planeOps (i,false) x) = p.forms.aux (i,false) (p.into e x) := by
  obtain ⟨x,rfl⟩ := p.E.surjective x
  rw [p.into_apply,← p.enc_generator]
  change p.into e (p.datum.a (i,false) (p.E x)) = _
  cases i
  · rw [p.axis_I,Siegel.complexI_apply,p.into_apply,map_smul]
    rfl
  · rw [p.axis_J,Siegel.conjugationJ_apply,p.into_apply,he]
    rfl

end NativePlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
