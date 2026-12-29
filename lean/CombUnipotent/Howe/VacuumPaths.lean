import CombUnipotent.Howe.VacuumWeighted
import CombUnipotent.Howe.FullAscending
import CombUnipotent.Howe.VacuumLifts

/-!
# Compact lifts and infinitesimal generators of the given real pair

Every scalar test on Schwartz space detects the infinitesimal action.
No smooth vector topology on the algebraic coinvariants is assumed.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

variable {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A)
  {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι} {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)

abbrev vacuumPart := vacuumSpace (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim)

theorem actual_vacua :
    PolynomialActions.CompactAgreement P.ω (ClassicalLift.source S A) (ClassicalLift.target S A)
      S.native.defining.data.rep A.native.defining.data.rep
      A.native.K.subtype S.native.K.subtype
      (ClassicalLift.compactLift (S := A) P.source.standard.line) (ClassicalLift.compactLift (S := S) P.target.standard.line) :=
  Cycle.Stabilizer.FamilyBounds.agreement P.target.standard.line P.source.standard.line P.normalized

variable {P Z} {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  (h : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)

include h in
theorem Model.VacuumMap.native_compact :
    (∀ z : A.native.K, ∀ u : vacuumPart P,
      (transferAction e Z.polynomialSource (ClassicalLift.compactLift P.source.standard.line z) u).val =
        (P.ω.atPoint (1,z.val)).op u.val) ∧
    ∀ z : S.native.K, ∀ u : vacuumPart P,
      (transferAction e Z.polynomialCompact (ClassicalLift.compactLift P.target.standard.line z) u).val =
        (P.ω.atPoint (z.val,1)).op u.val :=
  h.compact (V := A.V) (W := S.V) P.model.implements (actual_vacua P)

include h in
theorem Model.VacuumMap.native_source (u : Coordinate A.V) (p : Pol ι)
    (L : Analysis.Model P.dim →L[ℂ] ℂ) :
    L (e (Z.omega (HC.direction A.space u) p)).val =
      let Y := A.native.paths P.source.finite
      ∑ k, Y.coeff u k * deriv (fun t ↦ L ((P.ω.atPoint (1,Y.line k t)).op (e p).val)) 0 := by
  obtain ⟨w⟩ := (P.native_axes Z.chart Z.oscillator Z.onto).1
  have he : e (Z.omega (HC.direction A.space u) p) =
      Z.vacuumSourceLie (HC.direction A.space u) (e p) := h.derived 0 _ p
  rw [he]
  exact w.combine u (e p).val L

include h in
theorem Model.VacuumMap.native_target (u : Coordinate S.V) (p : Pol ι)
    (L : Analysis.Model P.dim →L[ℂ] ℂ) :
    L (e (Z.omegaLeft (HC.direction S.space u) p)).val =
      let Y := S.native.paths P.target.finite
      ∑ k, Y.coeff u k * deriv (fun t ↦ L ((P.ω.atPoint (Y.line k t,1)).op (e p).val)) 0 := by
  obtain ⟨w⟩ := (P.native_axes Z.chart Z.oscillator Z.onto).2
  have he : e (Z.omegaLeft (HC.direction S.space u) p) =
      Z.vacuumTargetLie (HC.direction S.space u) (e p) := h.derived _ 0 p
  rw [he]
  exact w.combine u (e p).val L

end BMSZ.AC
