import CombUnipotent.Howe.PolarVacuum

/-!
# Integration along a single complex ray

The polar decomposition makes the phase independent of the variable
of integration. Absolute integrability therefore gives a strictly
positive real factor in the output.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical InnerProductSpace
open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Analysis.Sharp
open scoped ComplexConjugate

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A} {X : Theory.Action A.G}
  {m : Measure A.G} [m.IsHaarMeasure]

theorem ray_integral {G : Type*} [MeasurableSpace G] {μ : Measure G} (hm : μ ≠ 0)
    {f : G → ℂ} (hf : Integrable f μ) {z : ℂ} (hz : ‖z‖ = 1)
    (h : ∀ g, ∃ r : ℝ, 0 < r ∧ f g = z * (r : ℂ)) :
    ∃ r : ℝ, 0 < r ∧ (∫ g, f g ∂μ) = z * (r : ℂ) := by
  have e (g : G) : 0 < ‖f g‖ ∧ f g = z * (‖f g‖ : ℂ) := by
    obtain ⟨r,hr,hg⟩ := h g
    rw [hg,norm_mul,hz,one_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact ⟨hr,rfl⟩
  refine ⟨_,Positive.integral_positive hm hf.norm (fun g ↦ (e g).1),?_⟩
  rw [← integral_complex_ofReal,← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ (e g).2)

variable (Q) in
theorem polar_average {f : A.G → ℂ} {χ : A.native.K → ℂ}
    (h : PolarPositive A χ f) (hm : MatchesVacuum Q χ)
    (hi : ∀ u, Integrable (fun g ↦ f g * Q.ω.vacuum (u,g)) m) :
    PolarPositive S Q.targetCharacter (fun u ↦ ∫ g, f g * Q.ω.vacuum (u,g) ∂m) := by
  intro u x hx
  have hz : ‖Q.targetCharacter u‖ = 1 := by
    rw [← target_phase]
    exact (rotates Q.normalized u.prop A.native.K.one_mem).norm
  exact ray_integral (NeZero.ne m) (hi _) hz (polar_product Q h hm u hx)

variable (Q) in
theorem vacuum_translation (s : S.G) (g : A.G) :
    Q.ω.coeff (1,g) ((Symplectic.target Q.ω).act s (Vacuum.vector Q.dim))
      (Vacuum.vector Q.dim) = Q.ω.vacuum (s,g) := by
  change Q.ω.coeff (1,g) ((Q.ω.atPoint (s,1)).op (Vacuum.vector Q.dim)) _ = _
  rw [Oscillator.coeff,Implementer.coeff_apply,← Q.ω.mul,bar_vector,
    Oscillator.vacuum_eq,show (1,g) * (s,1) = (s,g) by simp]

end BMSZ.Howe.SmoothTower
