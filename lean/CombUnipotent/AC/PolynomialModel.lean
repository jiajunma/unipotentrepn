import CombUnipotent.AC.FullActions
import CombUnipotent.AC.Weighted
import CombUnipotent.AC.RealizedLength

/-! # A single algebraic model before the orbit and module are specified -/

noncomputable section

namespace BMSZ.AC
open Module BMSZ.Orbit BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.Moment.Fock
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

/-- JAMS 8.3 with arbitrary finite compatible modules, including mixed sheets. -/
def Model.FiniteGeneration (Z : Model s t α β b) : Prop :=
  letI := moment_tower (of_pullback α β Z.src)
  letI := moment_tower (of_pullback β α Z.tgt)
  letI := moment_comm (V := V) (W := W) (ι := ι)
  letI := moment_scalar (V := V) (ι := ι)
  Sheet s → ∀ (M : Type) [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] [Module.Finite (Poly V) M]
    (u : G → M →+ M) (d : Compatible s u), Rational s (compactOp d) →
      Module.Finite (Poly W) (Theta (Poly V) (Poly W) a u)

theorem Model.finite_generation : Z.FiniteGeneration := by
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := V) (W := W) (ι := ι)
  let := moment_scalar (V := V) (ι := ι)
  intro hs M _ _ _ _ _ u d hr
  exact lemma_8_3 d Z.actions hs hr Z.chart Z.src Z.tgt

/-- The four conclusions on a fixed quotient model. The scalar structures
in the graded formula come from the actual two moment substitutions. -/
def Model.PolynomialResults : Prop :=
  letI := moment_tower (of_pullback α β Z.src)
  letI := moment_tower (of_pullback β α Z.tgt)
  letI := moment_comm (V := V) (W := W) (ι := ι)
  letI := moment_scalar (V := V) (ι := ι)
  Z.FiniteGeneration ∧ WeightedComparison Z ∧ Z.Realization ∧ AlgebraicLength Z

theorem Model.polynomial_results : Z.PolynomialResults := by
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := V) (W := W) (ι := ι)
  let := moment_scalar (V := V) (ι := ι)
  exact ⟨Z.finite_generation,Z.weighted_comparison,Z.realization,Z.algebraic_length⟩

/-- Issue 262. The polarization and the two compact actions work simultaneously
for all source modules and filtrations, without picking a regular descent. -/
def PolynomialModel (s : Cover G Q) (t : Cover H P) : Prop :=
  P.IsHoweDual Q →
    ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
      (β : (Fin d → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)),
        letI := (pullback α β).toAlgebra
        letI := (pullback β α).toAlgebra
        ∃ (a : G → Pol (Fin d) → Pol (Fin d))
          (b : TargetMove (Poly V) (Poly W) H a) (Z : Model s t α β b), Z.PolynomialResults

theorem polynomial_model (s : Cover G Q) (t : Cover H P) : PolynomialModel s t := by
  intro hd
  obtain ⟨d,α,β,C,ho⟩ := FullChart.coordinates hd
  let _ := (pullback α β).toAlgebra
  let _ := (pullback β α).toAlgebra
  let Z := FullChart.model C ho rfl rfl s t
  exact ⟨d,α,β,_,_,Z,Z.polynomial_results⟩

end BMSZ.AC
