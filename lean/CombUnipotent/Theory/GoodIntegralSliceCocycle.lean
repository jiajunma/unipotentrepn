import CombUnipotent.Theory.GoodIntegralSliceCharts

/-! # The normalized transition multiplier on left cosets -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (θ : S →* ℂ)

/-- The multiplier for two representatives of the same left coset. -/
def multiplier (x y : G) : ℂ :=
  if h : x*y⁻¹ ∈ S then θ ⟨x*y⁻¹,h⟩ else 0

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem multiplier_apply (s : S) (y : G) :
    multiplier θ (s.val * y) y = θ s := by
  have h : s.val * y * y⁻¹ ∈ S := by rw [mul_inv_cancel_right]; exact s.prop
  rw [multiplier,dite_eq_left h]
  exact congrArg θ (Subtype.ext (mul_inv_cancel_right ..))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cocycle (x y w : G) (hxy : pr S x = pr S y) (hyw : pr S y = pr S w) :
    multiplier θ x y * multiplier θ y w = multiplier θ x w := by
  obtain ⟨s,rfl⟩ := (quotient _ _).mp hxy
  obtain ⟨t,rfl⟩ := (quotient _ _).mp hyw
  rw [multiplier_apply,multiplier_apply,← mul_assoc,← Subgroup.coe_mul,
    multiplier_apply,map_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem normalized (s : S) (y : G) :
    θ s * multiplier θ ((s⁻¹).val * y) y = 1 := by
  rw [multiplier_apply,← map_mul,mul_inv_cancel,map_one]

variable [FiniteDimensional ℝ D] [T2Space G]
  {T : Submodule ℝ (D →L[ℝ] D)} {θ}

/-- Extend locally out of the subgroup in matrix coordinates at a
specified lift. The formula is only asserted on the subgroup. -/
theorem local_multiplier (n : Model (B.comp S.subtype) T) (hc : Continuous θ)
    {g : G} (hg : g ∈ S) :
    ∃ f : (D →L[ℝ] D) → ℂ, ContDiffAt ℝ ∞ f (B g) ∧
      ∀ᶠ a in 𝓝 g, ∀ ha : a ∈ S, θ ⟨a,ha⟩ = f (B a) := by
  let s : S := ⟨g,hg⟩
  obtain ⟨f,hf,h⟩ := n.character hc s
  refine ⟨f,hf,?_⟩
  have ht : ∀ᶠ a in 𝓝[(S : Set G)] g, ∀ ha : a ∈ S, θ ⟨a,ha⟩ = f (B a) := by
    refine (eventually_nhds_subtype_iff (S : Set G) s
      (fun a ↦ ∀ ha : a ∈ S, θ ⟨a,ha⟩ = f (B a))).mp ?_
    filter_upwards [h] with a ha
    exact fun _ ↦ ha.symm
  filter_upwards [eventually_nhdsWithin_iff.mp ht] with a ha
  exact fun h ↦ ha h h

end Slice

end BMSZ.Theory.GoodIntegral.Directional
