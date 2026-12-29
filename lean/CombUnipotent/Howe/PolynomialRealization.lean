import CombUnipotent.Howe.PolynomialCurve
import CombUnipotent.Howe.PolynomialSheets
import CombUnipotent.AC.Length

/-!
# Harish-Chandra realization on the full algebraic quotient of JAMS §8.2

The source need not have finite length for the action construction.
Use the same target matrix curve on every class. No completion or
closure of either family of relations enters this construction.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}

open ClassicalSpace.PolarOrbit.Infinitesimal
namespace Model
variable (Z : Model s t α β b) (M : HC s X)
  (ht : ClassicalCover t)
  (h : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)

include ht h in
theorem full_derivative (A : P.k) :
    ∃ c : ℂ → H, c 0 = 1 ∧ ContinuousAt (fun z ↦ t.vacuum (c z)) 0 ∧
      (∀ u : Coordinate W, HasDerivAt (fun z ↦ u (t.rep (c z)).toLinearMap) (u A.val) 0) ∧
      ∀ (x : Z.Full M) (f : Dual ℂ (Z.Full M)),
        HasDerivAt (fun z ↦ f (Z.K M (c z) x)) (f (Z.D M (compactAxis A) x)) 0 := by
  obtain ⟨c,hc,hv⟩ := ht.vacuum_curve h A
  refine ⟨c,hc.origin,hv.derivative.continuousAt,curve_entry hc,?_⟩
  intro x f
  obtain ⟨y,rfl⟩ := (Z.relations M).mkQ_surjective x
  induction y using TensorProduct.inductionOn with
  | tmul p u => exact Z.move_derivative hc hv p (f.comp ((Z.q M).flip u))
  | add _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb

def fullHC (ht : ClassicalCover t)
    (h : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature) :
    HC t (Z.Full M) where
  K := Z.fullCompact M
  D := Z.fullLie M
  lie := Z.full_bracket M
  cov := Z.full_covariant M
  reg := Z.full_rational M ht
  diff := Z.full_derivative M ht h

theorem realizes_full : Z.Realizes M (Z.fullHC M ht h) :=
  ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

include ht h in
theorem realize_full : ∃ T : HC t (Z.Full M), Z.Realizes M T :=
  ⟨Z.fullHC M ht h,Z.realizes_full M ht h⟩

end Model
end BMSZ.AC
