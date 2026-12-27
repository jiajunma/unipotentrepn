import CombUnipotent.Analysis.OpenCellGeometryOpen
import CombUnipotent.Analysis.OpenCellInductionQuotient

/-! # Surjectivity from membership of compactly supported smooth products -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Topology ContDiff

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G] [μ.IsMulLeftInvariant]
  [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W] [T2Space E]
  (d : Extension μ M)

namespace Extension

/-- A pointwise lift suffices. It need not be continuous or even linear. -/
theorem surjective_of_products {κ : Y → ℝ}
    (hn : ∀ y, (∫ g, κ (M.a g y) ∂μ) = 1)
    (hm : ∀ w : fixed M.δ, ∃ z, ∀ y,
      M.fib.ev y (d.ι z) = (κ y : ℂ) • M.fib.ev y w.val) :
    Function.Surjective d.map := by
  intro w
  obtain ⟨z,hz⟩ := hm w
  refine ⟨z,Subtype.ext (M.fib.separate _ _ (fun y ↦ ?_))⟩
  have h := M.fib.evaluate d.bound z y
  have he (g : G) : (χ g • ρ g) (M.fib.ev (M.a g y) (d.ι z)) =
      (κ (M.a g y) : ℂ) • M.fib.ev y w.val := by
    rw [hz,map_smul,← M.fib.action,w.prop g]
  apply h.unique
  intro L
  refine ⟨(h L).1,?_⟩
  simp only [he,map_smul,smul_eq_mul,integral_mul_const,integral_complex_ofReal,hn,
    Complex.ofReal_one,one_mul]

variable [IsTopologicalAddGroup E] [PolynormableSpace ℂ F]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology W]

omit [T2Space E] in
theorem open_of_onto (h : Function.Surjective d.map) : IsOpenMap d.map := by
  have : PolynormableSpace ℂ (CompletedTensor E F) := CompletedTensor.polynormable
  have : FirstCountableTopology (CompletedTensor E F) := CompletedTensor.first_countable
  have : FirstCountableTopology (fixed M.δ) :=
    TopologicalSpace.firstCountableTopology_induced _ W Subtype.val
  have : CompleteSpace (fixed M.δ) := fixed_closed.isComplete.completeSpace_coe
  have : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
  have := frechet_baire (fixed M.δ)
  exact open_of_surjective d.map h

/-- Membership only for products by a scalar smooth profile of a quotient
radius. Neither normalization nor a continuous vector lift is an input. -/
theorem open_of_slice
    [TopologicalSpace G] [T2Space G] [OpensMeasurableSpace G]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {X Y₀ : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y₀] [T2Space Y₀]
    {a : G → Y₀ → Y₀} {t : G → ℝ}
    (pr : Y → Y₀) (ha : ∀ g y, pr (M.a g y) = a g (pr y))
    (S : Slice a t X) (ht : IsProperMap t)
    (hm : ∀ r : Y₀ → ℝ, (∀ g x, r (a g (S.base x)) = t g) →
      ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∀ w : fixed M.δ, ∃ z, ∀ y,
        M.fib.ev y (d.ι z) = (b (r (pr y)) : ℂ) • M.fib.ev y w.val) :
    IsOpenMap d.map ∧ Function.Surjective d.map := by
  obtain ⟨r,b,_,hr,hb,hc,_,_,h⟩ := S.profile μ ht
  have hs := d.surjective_of_products (κ := fun y ↦ b (r (pr y)))
    (fun y ↦ by simp only [ha]; exact (h _).2) (hm r hr b hb hc)
  exact ⟨d.open_of_onto hs,hs⟩

end Extension

end BMSZ.Analysis.OpenCell.Induction
