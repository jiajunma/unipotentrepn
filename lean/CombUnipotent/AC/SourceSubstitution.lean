import CombUnipotent.AC.SliceBasis
import CombUnipotent.AC.Full
import CombUnipotent.AC.SmallExcess
import CombUnipotent.Analysis.IntegralInfinitesimalPullback

/-! # The actual source substitution in independent coordinates -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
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

open MvPolynomial Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

/-- Restrict the given moment action to the variables in a slice frame. -/
def Affine.Frame.substitution {V δ : Type} [AddCommGroup V] [Module ℂ V]
    {Q : ClassicalSpace V} (d : Affine.Frame Q δ) (ι : Type)
    [Algebra (Poly V) (Pol ι)] : MvPolynomial δ ℂ →ₐ[ℂ] Pol ι :=
  MvPolynomial.aeval fun i ↦ algebraMap (Poly V) (Pol ι) (MvPolynomial.X (d.linear i))

namespace Model

include Z

theorem source_atom (u : Coordinate V) :
    algebraMap (Poly V) (Pol ι) (MvPolynomial.X u) = quadratic α β u := by
  rw [Z.src]
  exact aeval_X _ _

theorem source_eval (z : ι → ℂ) (p : Poly V) :
    eval z (algebraMap (Poly V) (Pol ι) p) = ev (P.momentRight Q (β z)) p := by
  rw [Z.src,← aeval_eq_eval,pullback_eval,Z.chart.adj]
  rfl

theorem substitution_eval (z : ι → ℂ) (p : MvPolynomial δ ℂ) :
    eval z (d.substitution ι p) =
      Affine.evaluate (Q := Q)
        ⟨P.momentRight Q (β z),P.momentRight_mem_p Q Z.chart.dual _ (Z.chart.polarized z)⟩
        (basisEquiv d p) := by
  let y : Q.p :=
    ⟨P.momentRight Q (β z),P.momentRight_mem_p Q Z.chart.dual _ (Z.chart.polarized z)⟩
  change eval z (d.substitution ι p) = evaluate y (present d p)
  unfold Affine.Frame.substitution
  rw [evaluate_present]
  apply Infinitesimal.eval_substitution
  intro i
  rw [Z.source_eval]
  exact (evaluate_X y _).trans (linear_apply d i y)

/-- The ambient generators and their expansions in slice coordinates
act by the very same polynomials on the joint space. -/
theorem source_restrict (p : Poly V) :
    d.substitution ι ((basisEquiv d).symm (restrict Q p)) =
      algebraMap (Poly V) (Pol ι) p := by
  apply MvPolynomial.funext
  intro z
  rw [Z.substitution_eval,AlgEquiv.apply_symm_apply,eval_restrict,Z.source_eval]

theorem source_derivative (z v : ι → ℂ) (u : Coordinate V) :
    eval z (mkDerivation ℂ (fun i ↦ C (v i))
      (algebraMap (Poly V) (Pol ι) (MvPolynomial.X u))) =
      u (derivative P Q (β z) (β v)) := by
  rw [Z.source_atom]
  have h := (Infinitesimal.jet_direction z v).crossing α β u
  rw [Z.chart.adj,Z.chart.adj] at h
  exact h

end Model

end BMSZ.AC
