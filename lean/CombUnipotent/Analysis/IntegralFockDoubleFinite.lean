import CombUnipotent.Analysis.IntegralFockDoubleGroup

/-! # A standard covering kernel is finite and central -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Heisenberg RootDensity Symplectic Symplectic.Two
  Positive.ClassicalRoots MeasureTheory

namespace CoverData
variable {S : ClassicalGroup} (d : S.CoverData)

include d in
theorem other {x y : S.G} (hx : S.native.cover.proj x = 1)
    (hy : S.native.cover.proj y = 1) (hn : x ≠ 1) (hm : y ≠ 1) : x = y := by
  by_cases h : S.sig.kind = .M
  · let L := d.standard.line
    have px : S.native.defining.data.rep x = 1 := by
      change S.matrix.rep (S.native.cover.proj _) = (1:S.space.realGroup)
      rw [hx,map_one]
    have py : S.native.defining.data.rep y = 1 := by
      change S.matrix.rep (S.native.cover.proj _) = (1:S.space.realGroup)
      rw [hy,map_one]
    have h₀ : S.native.defining.data.rep (x*y) = 1 := by rw [map_mul,px,py,mul_one]
    have h₁ : S.native.defining.data.rep (y*y) = 1 := by rw [map_mul,py,mul_one]
    have h₂ : x*y = 1 := L.genuine h _ h₀ (by
      rw [L.mul _ (ker_compact px) _ (ker_compact py),L.deck h px hn,L.deck h py hm,neg_mul_neg,one_mul])
    have h₃ : y*y = 1 := L.genuine h _ h₁ (by
      rw [L.mul _ (ker_compact py) _ (ker_compact py),L.deck h py hm,neg_mul_neg,one_mul])
    exact mul_right_cancel (h₂.trans h₃.symm)
  exact d.linear h (hx.trans hy.symm)

include d in
theorem finite : (S.native.cover.proj.ker : Set S.G).Finite := by
  by_cases h : ∃ x : S.G, S.native.cover.proj x = 1 ∧ x ≠ 1
  · obtain ⟨x,hx,hn⟩ := h
    refine (Set.toFinite ({1,x} : Set S.G)).subset fun y hy ↦ ?_
    by_cases hm : y = 1
    · exact Or.inl hm
    exact Or.inr (d.other hy hx hm hn)
  refine (Set.finite_singleton (1 : S.G)).subset fun x hx ↦ ?_
  by_contra hn
  exact h ⟨x,hx,hn⟩

include d in
theorem central {z : S.G} (hz : S.native.cover.proj z = 1) (g : S.G) :
    g*z*g⁻¹ = z := by
  by_cases h : z = 1
  · simp [h]
  exact d.other (by rw [map_mul,map_mul,hz,mul_one,map_inv,mul_inv_cancel]) hz
    (fun he ↦ h (mul_left_cancel ((mul_inv_eq_one.mp he).trans (mul_one g).symm))) h

end CoverData
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
