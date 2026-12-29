import CombUnipotent.Howe.ProjectionToIntegral

/-!
# The two projections for a convergent pair

The convergence exponent and matrix integral are chosen once. The
orthogonal quotient, its bound, and both compact-finite arrows use
the same witness, as required by corrected JAMS Proposition 6.12.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

variable {P : SchrödingerPair S A} {ι : Type} [Fintype ι]
  [Algebra (Poly A.V) (Pol ι)] [Algebra (Poly S.V) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)} {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {a : ClassicalLift.Points A → Pol ι → Pol ι}
  {b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a}
  {Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b}
  {e : Pol ι ≃ₗ[ℂ] vacuumPart P}
  {π : A.G →* (E →L[ℂ] E)}
  {M : HC (ClassicalLift.source S A) X} {j : X →ₗ[ℂ] E}

variable (he : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e)
  (hx : RealizesFinite P.source π M j)
  (hv : Cycle.Stabilizer.VacuumSquares (ClassicalLift.source S A) (ClassicalLift.target S A)
    A.space.gradingSignature S.space.gradingSignature)

open Analysis MeasureTheory Analysis.RootDensity Topology

variable {σ : A.G →* (F →L[ℂ] F)} {J : Pairing E F}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {r : Seminorm ℂ (CompletedTensor E (Analysis.Model P.dim))}
  {s : Seminorm ℂ (CompletedTensor F (Analysis.Model P.dim))} {c : ℝ}
  {T : HC (ClassicalLift.target S A) (Z.Full M)}
  (I : MatrixIntegral dg (coefficients π J) (fun h ↦ P.ω.coeff (1,h)) r s c)
  (hc : Contragredient P.source π σ J)

open Analysis.ActualMargins

include he hx hv hc in
theorem convergent_projection (hr : Z.Realizes M T) (hl : M.FiniteLength)
    (m : Measure A.G) [m.IsHaarMeasure]
    (h : Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
      S.sig.dim A.native.profile π J) :
    ∃ η, 0 < first S.sig A.sig η ∧
      Bounded A.native.geometry A.sig.kind.mult η A.native.profile π J ∧
      ∃ r s d, ∃ L : MatrixIntegral m (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) r s d,
        0 < d ∧ Projects P.ω L π ∧
        Contragredient P.target ((Symplectic.target P.ω).onQuotient L)
          ((Symplectic.target P.ω).onRight L) (Pairing.reduce L.form) ∧
        Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig η) S.native.profile
          ((Symplectic.target P.ω).onQuotient L) (Pairing.reduce L.form) ∧
        IntegralProjection P π Z e M j T L := by
  obtain ⟨η,hη,hb,r,s,d,L,hd,hp,hc',hb'⟩ := P.convergent_quotient hc m h
  exact ⟨η,hη,hb,r,s,d,L,hd,hp,hc',hb',integral_projection he hx hv L hc hr hl⟩

end BMSZ.AC.Model
