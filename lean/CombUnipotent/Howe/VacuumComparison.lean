import CombUnipotent.Howe.VacuumPresentation

/-!
# The normalized Fock comparison on the given oscillator

The maps use the specified vacuum vector, including for zero joint
dimension. This identifies the full algebraic quotient prior to taking
any filtration. No completion or Hausdorff quotient is used.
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

def VacuumComparison : Prop :=
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := A.V) (W := S.V) (ι := ι)
  let := moment_scalar (V := A.V) (ι := ι)
  ClassicalCover (ClassicalLift.source S A) ∧ ClassicalCover (ClassicalLift.target S A) ∧
    Dense (vacuumPart P : Set (Analysis.Model P.dim)) ∧ WeightedComparison Z ∧
    ∃! e : Pol ι ≃ₗ[ℂ] vacuumPart P, ∃ h : Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e,
      (∀ k : A.native.K, ∀ u : vacuumPart P,
        (transferAction e Z.polynomialSource (ClassicalLift.compactLift P.source.standard.line k) u).val =
          (P.ω.atPoint (1,k.val)).op u.val) ∧
      (∀ k : S.native.K, ∀ u : vacuumPart P,
        (transferAction e Z.polynomialCompact (ClassicalLift.compactLift P.target.standard.line k) u).val =
          (P.ω.atPoint (k.val,1)).op u.val) ∧
      (∀ (u : Coordinate A.V) (p : Pol ι) (L : Analysis.Model P.dim →L[ℂ] ℂ),
        L (e (Z.omega (HC.direction A.space u) p)).val =
          let Y := A.native.paths P.source.finite
          ∑ k, Y.coeff u k * deriv (fun t ↦ L ((P.ω.atPoint (1,Y.line k t)).op (e p).val)) 0) ∧
      (∀ (u : Coordinate S.V) (p : Pol ι) (L : Analysis.Model P.dim →L[ℂ] ℂ),
        L (e (Z.omegaLeft (HC.direction S.space u) p)).val =
          let Y := S.native.paths P.target.finite
          ∑ k, Y.coeff u k * deriv (fun t ↦ L ((P.ω.atPoint (Y.line k t,1)).op (e p).val)) 0) ∧
      (∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
        (Z.relations M).map (TensorProduct.congr e (LinearEquiv.refl ℂ X)).toLinearMap =
          nativeRelations P Z M ∧
        Z.vacuumRelations e M = nativeRelations P Z M ∧
        ∃ q : Z.Full M ≃ₗ[ℂ] Z.VacuumFull e M, ∀ p x, q (Z.q M p x) = Z.vacuumClass e M (e p) x) ∧
      h.Weighted

theorem vacuum_comparison : VacuumComparison P Z := by
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := A.V) (W := S.V) (ι := ι)
  let := moment_scalar (V := A.V) (ι := ι)
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  obtain ⟨e,h,_⟩ := Z.vacuum_coordinates P.model.basis
  refine ⟨hs,ht,Z.vacuum_dense P.model.basis,Z.weighted_comparison,e,
    ⟨h,h.native_compact.1,h.native_compact.2,h.native_source,h.native_target,?_,h.weighted⟩,?_⟩
  · intro X _ _ M
    exact ⟨h.native_relations M,h.native_presentation M,h.quotient M,h.quotient_apply M⟩
  rintro d ⟨hd,_⟩
  exact hd.unique h

end BMSZ.AC
