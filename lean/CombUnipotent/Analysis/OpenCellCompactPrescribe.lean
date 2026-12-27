import CombUnipotent.Analysis.OpenCellCompactCover

/-! # Recovering arbitrary equivariant smooth sections from the averaging operator -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction Induction.Packing Kernel
variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Induction.Model H Y F W χ ρ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
  {X Y₀ I : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
  {a : G → Y₀ → Y₀} {t : G → ℝ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]


/-- The fibre function need not initially belong to the vector-valued model. -/
def Realized (d : Extension μ M) (s : Y → E) : Prop :=
  ∃ z, ∀ y, M.fib.ev y (d.map z).val = s y

omit [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace E]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]
  [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G] [IsUniformAddGroup E]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
theorem prescribed (d : Extension μ M) {s : Y → E}
    (he : ∀ g y, (χ g • ρ g) (s (M.a g y)) = s y)
    {κ : Y → ℝ} (hn : ∀ y, (∫ g, κ (M.a g y) ∂μ) = 1)
    (hm : ∃ z, ∀ y, M.fib.ev y (d.ι z) = (κ y : ℂ) • s y) :
    Realized d s := by
  obtain ⟨z,hz⟩ := hm
  refine ⟨z,fun y ↦ ?_⟩
  have h := M.fib.evaluate d.bound z y
  have he' (g : G) : (χ g • ρ g) (M.fib.ev (M.a g y) (d.ι z)) =
      (κ (M.a g y) : ℂ) • s y := by
    rw [hz,map_smul,he]
  apply h.unique
  intro L
  refine ⟨(h L).1,?_⟩
  simp only [he',map_smul,smul_eq_mul,integral_mul_const,integral_complex_ofReal,hn,
    Complex.ofReal_one,one_mul]

omit [FirstCountableTopology W] in
theorem prescribe (d : Extension μ M)
    (pr : Y → Y₀) (ha : ∀ g y, pr (M.a g y) = a g (pr y))
    (S : Slice a t X) (ht : IsProperMap t)
    (ev : Y → F →L[ℂ] ℂ) (hval : ∀ y f, ev y f = M.value f y)
    (P : Kernel.Atlas pr ev I V)
    (hc : ∀ i, ∃ (g : V → G) (x : V → X),
      (∀ z, pr (P.lift i z) = a (g z) (S.base (x z))) ∧
      ContDiff ℝ ∞ (fun z ↦ t (g z)))
    {s : Y → E} (hs : P.Section s) (heq : ∀ g y, (χ g • ρ g) (s (M.a g y)) = s y) :
    Realized d s := by
  obtain ⟨r,b,_,hr,hb,_,_,hk,h⟩ := S.profile μ ht
  have h₁ (y) : (∫ g, b (r (pr (M.a g y))) ∂μ) = 1 := by
    simp only [ha]
    exact (h _).2
  have h₂ (i) : ContDiff ℝ ∞ (fun z ↦ (b (r (pr (P.lift i z))) : ℂ)) := by
    obtain ⟨g,x,hg,hx⟩ := hc i
    simp only [hg,hr]
    exact Complex.ofRealCLM.contDiff.comp (hb.comp hx)
  let T := fun y ↦ (M.fib.ev y).comp d.ι
  have he (y v f) : T y (pureTensor v f) = ev y f • v := by
    rw [hval,show T y (pureTensor v f) = M.fib.ev y (d.ι (pureTensor v f)) from rfl,
      d.pure,M.pure]
  apply prescribed d heq (κ := fun y ↦ b (r (pr y))) h₁
  exact P.compact_lift he hs (fun y ↦ (b (r y) : ℂ)) h₂
    (hk.comp_left Complex.ofReal_zero)
end Compact
end BMSZ.Analysis.OpenCell
