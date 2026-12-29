import CombUnipotent.Howe.TraceConjugate
import CombUnipotent.Howe.CentralPolynomial
import CombUnipotent.Analysis.ThetaDerived

/-! # Monic identities for all the invariant ordered traces -/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open LinearMap Polynomial

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] {S : ClassicalGroup} {d : S.CoverData}
  {π : S.G →* (E →L[ℂ] E)} {ι : Type} [Fintype ι]
  (a : Module.Basis ι ℝ (real S.space))

theorem trace_central_polynomial [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
    (h : CasselmanWallach d π) (w : WeakAction (S := S) π) (m : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ 0 < p.natDegree ∧
      aeval (traces S.sig a (Theta.derived d w) m 1) p = 0 := by
  let T := traces S.sig a (Theta.derived d w) m 1
  have hc : Continuous T := traces_continuous _ _ _ (fun X ↦
    (WeakAction.operator d w (toTangent S X)).continuous) _ _
  have he (g : S.G) : Commute T (π g).toLinearMap :=
    traces_commute S.sig S.matrix (S.native.cover.proj g) a _ _
      (Theta.derived_conjugate d w g) m
  obtain ⟨p,hp,hz⟩ := central_polynomial h hc he
  refine ⟨p * X,hp.mul monic_X,?_,?_⟩
  · rw [natDegree_mul_X hp.ne_zero]
    exact Nat.succ_pos _
  change aeval T (p * X) = 0
  rw [map_mul,hz,zero_mul]

end BMSZ.Howe.Scale
