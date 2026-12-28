import CombUnipotent.Theory.GoodIntegralSliceQuotient

/-! # Local coordinates on a translated chart of the coset space -/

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

namespace Section
variable (p : Section B S E)

/-- Near an arbitrary element of the inverse image of a chart, the
quotient coordinate is smooth in the entries of a chosen matrix lift. -/
theorem local_formula (i : G) {y : G} (h : pr S y ∈ p.domain i) :
    ∃ f : (D →L[ℝ] D) → E, ContDiffAt ℝ ∞ f (B y) ∧
      ∀ᶠ g in 𝓝 y, pr S g ∈ p.domain i ∧ p.z i (pr S g) = f (B g) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨s,hs⟩ := (quotient y (p.lift i x)).mp hx.symm
  let r (g : G) := s.val⁻¹ * g * i⁻¹
  let A (a : D →L[ℝ] D) := B s.val⁻¹ * a * B i⁻¹
  have e0 : r y = p.u x := by
    simp only [r,hs,lift,inv_mul_cancel_left,mul_inv_cancel_right]
  have eh (g : G) : A (B g) = B (r g) := by simp only [r,A,map_mul]
  have ht : Tendsto r (𝓝 y) (𝓝 (p.u x)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).tendsto' _ _ e0
  refine ⟨p.v ∘ A,?_,?_⟩
  · have hc : ContDiffAt ℝ ∞ p.v (A (B y)) := by rw [eh,e0]; exact p.coordinates x
    exact hc.comp _ ((contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const)
  · filter_upwards [ht.eventually (p.nearby x)] with g hg
    let t := p.v (B (r g))
    have he : pr S g = pr S (p.lift i t) := by
      refine (quotient _ _).mpr ⟨⟨_,S.mul_mem s.prop hg⟩,?_⟩
      change g = s.val * (r g * (p.u t)⁻¹) * (p.u t * i)
      unfold r
      group
    rw [Function.comp_apply,eh]
    exact ⟨⟨t,he.symm⟩,by rw [he]; exact p.coord i t⟩

end Section

end Slice

end BMSZ.Theory.GoodIntegral.Directional
