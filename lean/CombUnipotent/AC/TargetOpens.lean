import CombUnipotent.AC.RankPolynomial
import CombUnipotent.AC.Full

/-! # Target rank tests under the given chart substitution -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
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

namespace Model

include Z in
theorem target_eval (z : ι → ℂ) (q : Poly W) :
    MvPolynomial.eval z (algebraMap (Poly W) (Pol ι) q) =
      ev (P.momentLeft Q (β z)) q := by
  rw [Z.tgt,← MvPolynomial.aeval_eq_eval,pullback_eval,Z.chart.adj]
  rfl

variable {xs : DualPart} {x : Module.End ℂ W}
include Z in
theorem target_open (hx : x ∈ shape P xs) :
    ∃ q : Poly W, RankProduct xs x q ∧ ev x q = 1 ∧
      ∀ z, P.momentLeft Q (β z) ∈ shapeClosure P xs →
        MvPolynomial.eval z (algebraMap (Poly W) (Pol ι) q) ≠ 0 →
          P.momentLeft Q (β z) ∈ shape P xs := by
  obtain ⟨q,hq,he,hc⟩ := rank_open hx
  refine ⟨q,hq,he,fun z hz hne ↦ hc _ hz ?_⟩
  rwa [Z.target_eval] at hne

end Model

end BMSZ.AC
