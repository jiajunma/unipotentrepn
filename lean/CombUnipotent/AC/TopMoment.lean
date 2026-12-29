import CombUnipotent.AC.FrameModules
import CombUnipotent.AC.GraphAlong
import CombUnipotent.AC.TargetOpens
import CombUnipotent.AC.SourceFlat
import CombUnipotent.AC.Boundary

/-! # The closed point hypothesis for the original polarized moment -/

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

open MvPolynomial Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

namespace Model

variable {M : Type} [AddCommGroup M] [Module (MvPolynomial δ ℂ) M]
  {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
  (h : DualPart.RegularDescent xs (finrank ℂ V))
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
  (hs : d.locus M ⊆ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))

theorem chart_character (χ : Pol ι →ₐ[ℂ] ℂ) :
    ∃ z : ι → ℂ, ∀ p, χ p = eval z p := by
  let z := fun i ↦ χ (MvPolynomial.X i)
  have hχ : χ = aeval z := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
  exact ⟨z,fun p ↦ by rw [hχ,aeval_eq_eval]⟩

include Z h he hx hq hs in
/-- The test is imposed only above the actual annihilator of M.
No finiteness, reducedness or nonzero hypothesis on M is needed. -/
theorem top_along :
    let := (d.substitution ι).toAlgebra
    Graph.Along ℂ (MvPolynomial δ ℂ) M (algebraMap (Poly W) (Pol ι) q) := by
  let := (d.substitution ι).toAlgebra
  dsimp only
  intro χ hn ha
  obtain ⟨z,hz⟩ := chart_character χ
  have hy : P.momentRight Q (β z) ∈ shapeClosure Q
      (DualPart.momentDescent xs (finrank ℂ V)) := by
    apply hs
    refine ⟨P.momentRight_mem_p Q Z.chart.dual _ (Z.chart.polarized z),fun r hr ↦ ?_⟩
    rw [← Z.substitution_eval,← hz]
    exact ha r hr
  have hcl : P.momentLeft Q (β z) ∈ shapeClosure P xs := by
    rw [← lemma_8_7 Z.chart.dual h ⟨x,hx⟩]
    exact ⟨_,hy,rfl⟩
  rw [hz,Z.target_eval] at hn
  obtain ⟨g,hg,hf⟩ := Z.source_flat_at d h (hq.detects hx hcl hn) hy he
  exact ⟨g,by rw [hz,hg]; exact one_ne_zero,hf⟩

end Model

end BMSZ.AC
