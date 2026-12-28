import CombUnipotent.Theory.GoodIntegralOscillatorSkewRelative

/-! # Eliminating the highest-line input for principal alternating minors -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

variable [LinearOrder ι] {J : ι → Prop} {p f w : Poly (Slot ι)}
  {χ : Point ι → ℂ} (hJ : ∀ i j, i < j → J j → J i)

include hJ in
theorem Joint.highest (h : Joint f p w) (hp : Highest p χ)
    (hs : Supported J p) (hf : Relative J f) : Highest w χ := by
  refine ⟨h.alternating hp.skew hf.skew,?_,?_⟩
  · intro r t he
    by_cases ht : J t.1
    · have hr := hJ _ _ he ht
      have hn : r ≠ t := fun e ↦ he.ne (congrArg Prod.fst e)
      exact h.zero (hp.raise _ _ he) (hf.fixed _ _ hr ht hn)
        (by rw [opposite_row]; exact hf.fixed _ _ ht hr hn.symm)
    exact outside (h.support hs hf.support) _ _ ht
  intro r
  by_cases hr : J r.1
  · exact h _ _ 1 (hp.weight r) (by rw [hf.determinant _ hr,one_smul])
      (by rw [opposite_row,hf.determinant _ hr,map_one,one_smul])
  exact h _ _ 0 (hp.weight r) (by rw [outside hf.support _ _ hr,zero_smul])
    (by rw [opposite_row,outside hf.support _ _ hr,map_zero,zero_smul])

include hJ in
theorem principal_line (hn : p ≠ 0) (hp : Highest p χ) (hs : Supported J p)
    (hf : Relative J f) : UniqueLine f p :=
  fun _ hw ↦ unique hp (Joint.highest hJ hw hp hs hf) hn

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
