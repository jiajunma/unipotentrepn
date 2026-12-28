import CombUnipotent.Theory.MixedParameterRowTriangular

/-! # Eliminating a maximal block coordinate -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [Fintype ι]
    {R : Type} [NormedDivisionRing R] [StarRing R] [NormedAlgebra ℝ R]
    (hs : ∀ x : R, x * star x = algebraMap ℝ R (‖x‖ ^ 2))

variable [DecidableEq ι]
variable {α : Type} [LinearOrder α] (a : ι → α)
variable (b : Subgroup (GL ι R)) (hb : ∀ g : GL ι R, g.val.BlockTriangular a → g ∈ b)
    (φ : GL ι R →* ℝ≥0) (hc : Central φ)

include hs hb hc in
theorem next (s : Finset ι) (g : GL ι R) (h : ∀ j ∉ s, Fixed g j)
    (i : ι) (hi : i ∈ s) (hm : ∀ j ∈ s, a j ≤ a i) :
    ∃ p : b, φ p.val = 1 ∧ ∃ k : (embed ι R).range,
      ∀ j ∉ s.erase i, Fixed (p.val * g * k.val) j := by
  obtain ⟨r,hr,k,e,hk⟩ := clear_row hs g i
  let c := Units.mk0 r hr
  let d := dilation R i c⁻¹
  let x := d * (g * k.val)
  have ex : ∀ l, x.val i l = (1 : Matrix ι ι R) i l := normalize _ i c e
  have hn (j) (hj : j ∉ s) : j ≠ i := fun hji ↦ hj (hji.symm ▸ hi)
  have hx (j) (hj : j ∉ s) : Fixed x j :=
    (dilation_fixed i c⁻¹ (hn j hj)).mul ((h j hj).mul (hk j (hn j hj) (h j hj)))
  let v := fun j ↦ (1 : Matrix ι ι R) j i - x.val j i
  have hv : v i = 0 := sub_eq_zero.mpr (ex i).symm
  have hv' (j) (hj : j ∉ s) : v j = 0 := sub_eq_zero.mpr ((hx j hj).1 i).symm
  have hu : shear i v hv ∈ b := hb _ (shear_tri a i v hv fun j hj ↦
    hv' j fun hj' ↦ not_le.mpr hj (hm j hj'))
  refine ⟨⟨shear i v hv * d,b.mul_mem hu (hb _ (dilation_tri a i c⁻¹))⟩,?_,k,?_⟩
  · change φ (shear i v hv * dilation R i c⁻¹) = 1
    rw [map_mul,shear_one,dilation_one φ hc,one_mul]
  intro j hj
  change Fixed (shear i v hv * d * g * k.val) j
  rw [mul_assoc,mul_assoc]
  by_cases he : j = i
  · subst j
    exact clear_column x i ex v hv fun _ ↦ rfl
  have out : j ∉ s := fun hj' ↦ hj (Finset.mem_erase.mpr ⟨he,hj'⟩)
  exact (shear_fixed i v hv j (hv' j out) he).mul (hx j out)

end Reduction
end BMSZ.Theory.MixedParameter.Segment
