import CombUnipotent.Analysis.NativeRallisSourceSquare

/-! # Integrating positive forms under a diagonal integrability test -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E]

open MeasureTheory

variable {G : Type} [MeasurableSpace G] {dg : Measure G}

theorem polarization (J : Form E) (x y : E) :
    J x y = (4:ℂ)⁻¹ * ((J (x+y) (x+y) - J (x-y) (x-y)) - Complex.I *
      (J (x+Complex.I • y) (x+Complex.I • y) - J (x-Complex.I • y) (x-Complex.I • y))) := by
  simp only [map_add, map_sub, map_smulₛₗ, RingHom.id_apply, Complex.conj_I,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem integrable_mixed (J : G → Form E)
    (h : ∀ x, Integrable (fun g ↦ J g x x) dg) (x y : E) :
    Integrable (fun g ↦ J g x y) dg := by
  have he : (fun g ↦ J g x y) = (fun g ↦ (4:ℂ)⁻¹ *
      ((J g (x+y) (x+y) - J g (x-y) (x-y)) - Complex.I *
      (J g (x+Complex.I • y) (x+Complex.I • y) - J g (x-Complex.I • y) (x-Complex.I • y)))) :=
    funext fun g ↦ polarization _ _ _
  rw [he]
  exact (((h _).sub (h _)).sub (((h _).sub (h _)).const_mul _)).const_mul _

def integralForm (J : G → Form E) (h : ∀ x, Integrable (fun g ↦ J g x x) dg) :
    Form E where
  toFun x :=
    { toFun := fun y ↦ ∫ g, J g x y ∂dg
      map_add' := by
        intro y z
        simp only [map_add]
        exact integral_add (integrable_mixed J h x y) (integrable_mixed J h x z)
      map_smul' := by
        intro r y
        simp only [map_smul, RingHom.id_apply]
        exact integral_smul _ _ }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    simp only [map_add,LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk]
    exact integral_add (integrable_mixed J h x z) (integrable_mixed J h y z)
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro z
    simp only [map_smulₛₗ,LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk]
    exact integral_smul _ _

theorem integrated (J : G → Form E) (f : G → E → ℝ)
    (hf : ∀ g x, 0 ≤ f g x) (he : ∀ g x, J g x x = ↑(f g x))
    (hi : ∀ x, Integrable (fun g ↦ f g x) dg) :
    ∃ p : Seminorm ℂ E, HasForm p ∧ ∀ x, (p x)^2 = ∫ g, f g x ∂dg := by
  have h (x) : Integrable (fun g ↦ J g x x) dg := by
    simp_rw [he]
    exact (hi x).ofReal
  have hJ (x : E) : integralForm J h x x = ↑(∫ g, f g x ∂dg : ℝ) := by
    change (∫ g, J g x x ∂dg) = _
    simp_rw [he, integral_complex_ofReal]
  have hn (x) : Nonnegative (integralForm J h x x) := by
    rw [hJ]
    exact ⟨integral_nonneg fun g ↦ hf g x,rfl⟩
  exact ⟨gauge hn, ⟨integralForm J h,gauge_square hn⟩,
    fun x ↦ Complex.ofReal_injective ((gauge_square hn x).symm.trans (hJ x))⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
