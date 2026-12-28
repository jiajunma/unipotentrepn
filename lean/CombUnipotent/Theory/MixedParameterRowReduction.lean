import CombUnipotent.Theory.MixedParameterRowStep

/-! # Compact triangular factorization and the character formula -/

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

variable (hk : ∀ k : (embed ι R).range, φ k.val = 1)

include hs hb hc hk

theorem reduce (s : Finset ι) (g : GL ι R) (h : ∀ j ∉ s, Fixed g j) :
    (∃ p : b, ∃ k : (embed ι R).range, p.val * k.val = g) ∧ φ g = 1 := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    by_cases e : s.Nonempty
    · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s a e
      obtain ⟨p,hp,k,ht⟩ := next hs a b hb φ hc s g h i hi hm
      obtain ⟨⟨p',k',he⟩,hφ⟩ := ih _ (Finset.erase_ssubset hi) _ ht
      constructor
      · refine ⟨p⁻¹*p',k'*k⁻¹,?_⟩
        change p.val⁻¹*p'.val*(k'.val*k.val⁻¹) = g
        rw [← mul_assoc,mul_assoc p.val⁻¹,he,← mul_assoc p.val⁻¹,
          inv_mul_cancel_left,mul_inv_cancel_right]
      rw [map_mul,map_mul,hp,hk,one_mul,mul_one] at hφ
      exact hφ
    have h1 : g = 1 := by
      apply Units.ext
      ext i j
      exact (h i (fun hi ↦ e ⟨i,hi⟩)).1 j
    rw [h1,map_one]
    exact ⟨⟨1,1,one_mul _⟩,rfl⟩

theorem factor (g : GL ι R) :
    (∃ p : b, ∃ k : (embed ι R).range, p.val * k.val = g) ∧ φ g = 1 :=
  reduce hs a b hb φ hc hk Finset.univ g (fun j hj ↦ (hj (Finset.mem_univ j)).elim)

end Reduction
end BMSZ.Theory.MixedParameter.Segment
