import CombUnipotent.Analysis.IntegralCompactRead
import CombUnipotent.Analysis.IntegralMarkCharacterLaws

/-! # The strongly continuous domain and character twists -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open MeasureTheory StarExact Symplectic
universe u
variable {K H : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [Group H] [TopologicalSpace H] {dk : Measure K} {i : K →* H}
  {U : Type u} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {t : H →* (U →L[ℂ] U)}

def strong (A : InductionStep.Associated.{u} H) : InductionStep.Associated.{u} H where
  has t v := (∀ x, Continuous fun g ↦ t g x) ∧ A.has t v
  unique h g := A.unique h.2 g.2
  effective h := A.effective h.2
  zero h := A.zero h.2
  exact := by
    intro X Y _ _ _ _ _ _ _ _ t r v h q ho hq e
    obtain ⟨a,b,ha,hb,hv⟩ := A.exact h.2 q ho hq e
    refine ⟨a,b,⟨?_,ha⟩,⟨?_,hb⟩,hv⟩
    · exact fun x ↦ (h.1 x.val).subtype_mk (fun g ↦ InductionStep.kernel_stable e g _ x.prop)
    · intro y
      obtain ⟨x,rfl⟩ := hq y
      simpa only [Function.comp_def,e] using q.continuous.comp (h.1 x)

variable [ContinuousSMul ℂ U] [IsTopologicalGroup H]

theorem twist_admits (h : Layers.Admits dk i t) (hi : Continuous i)
    (χ : UnitaryCharacter H) : Layers.Admits dk i (χ.twist t) := by
  have hc : Continuous fun k ↦ χ.val (i k)⁻¹ := χ.cont.comp hi.inv
  refine ⟨h.group,h.poly,h.separated,fun x ↦ hc.smul (h.strong x),?_⟩
  intro κ hκ x
  have ha : Continuous κ := hκ
  obtain ⟨v,hv⟩ := h.average _ (ha.mul hc) x
  refine ⟨v,fun L ↦ (hv L).trans ?_⟩
  change (∫ k, (κ k * χ.val (i k)⁻¹) * L (t (i k)⁻¹ x) ∂dk) =
    ∫ k, κ k * L (χ.val (i k)⁻¹ • t (i k)⁻¹ x) ∂dk
  simp only [map_smul,smul_eq_mul,mul_assoc]

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
