import CombUnipotent.Analysis.OpenCellFrechetConvolution
import CombUnipotent.Analysis.TensorQuotientMap

/-!
# Continuous linear integration on a smooth section space

A separate integrable majorant for each target seminorm suffices.
We construct the operator by vector integration in the given space.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet
open scoped NNReal

variable {G Z W : Type*} [MeasurableSpace G] {μ : Measure G}
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W]

/-- The seminorm on the source may depend on the requested target seminorm. -/
structure Control (μ : Measure G) (T : G → Z →L[ℂ] W) : Prop where
  measurable : ∀ z, StronglyMeasurable fun g ↦ T g z
  bound : ∀ r : Seminorm ℂ W, Continuous r → ∃ (a : G → ℝ) (p : Seminorm ℂ Z),
    Integrable a μ ∧ Continuous p ∧ (∀ g, 0 ≤ a g) ∧ ∀ g z, r (T g z) ≤ a g * p z

namespace Control

variable {T : G → Z →L[ℂ] W} (h : Control μ T)

include h in
theorem summable (z : Z) : SummableIn μ (fun g ↦ T g z) := by
  apply SummableIn.of_bound (h.measurable z)
  intro r hr
  obtain ⟨a,p,ha,_,_,hb⟩ := h.bound r hr
  exact ⟨_,ha.mul_const (p z),fun g ↦ hb g z⟩

variable [SigmaFinite μ] [IsUniformAddGroup W] [PolynormableSpace ℂ W]
  [CompleteSpace W] [T2Space W]

def linear : Z →ₗ[ℂ] W where
  toFun z := (h.summable z).integral
  map_add' x y := by
    apply (h.summable (x+y)).represents.unique
    intro L
    have hx := (h.summable x).represents L
    have hy := (h.summable y).represents L
    refine ⟨(h.summable _).scalar L,?_⟩
    simp only [map_add,hx.2,hy.2]
    exact (integral_add hx.1 hy.1).symm
  map_smul' c x := by
    apply (h.summable (c • x)).represents.unique
    intro L
    refine ⟨(h.summable _).scalar L,?_⟩
    simp only [RingHom.id_apply,map_smul,smul_eq_mul,((h.summable x).represents L).2]
    exact (integral_const_mul _ _).symm

variable [IsTopologicalAddGroup Z]

/-- The seminorm estimate proves continuity in the smooth topology. -/
def average : Z →L[ℂ] W := by
  refine ⟨h.linear,?_⟩
  apply (PolynormableSpace.withSeminorms ℂ W).continuous_of_continuous_comp
  rintro ⟨r,hr⟩
  obtain ⟨a,p,ha,hp,hpos,hb⟩ := h.bound r hr
  let c : ℝ≥0 := ⟨∫ g, a g ∂μ,integral_nonneg hpos⟩
  apply Seminorm.continuous_of_le (q := c • p) (continuous_const.mul hp)
  intro z
  refine ((h.summable z).integral_le hr).trans ?_
  refine (integral_mono ((h.summable z).bound r hr) (ha.mul_const (p z))
    (fun g ↦ hb g z)).trans_eq ?_
  rw [integral_mul_const]
  rfl

theorem represents (z : Z) : Represents μ (fun g ↦ T g z) (h.average z) :=
  (h.summable z).represents

end Control
end BMSZ.Analysis.OpenCell.Induction
