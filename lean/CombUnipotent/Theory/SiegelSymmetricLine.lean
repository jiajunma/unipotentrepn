import CombUnipotent.Theory.SiegelSymmetricRelative

/-! # The symmetric principal Fischer line -/

noncomputable section

namespace BMSZ.Theory.SiegelSymmetric
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)

variable {ι : Type} [Fintype ι]

variable [LinearOrder ι] {J : ι → Prop} {p f w : Poly (Slot ι)}
  {χ : ι → ℂ} (hJ : ∀ i j, i < j → J j → J i)

include hJ in
theorem inherited (h : Joint f p w) (hp : Highest p χ)
    (hs : Supported J p) (hf : Relative J f) : Highest w χ := by
  refine ⟨symmetric h hp.sym hf.sym,?_,?_⟩
  · intro r t he
    by_cases ht : J t
    · have hr := hJ _ _ he ht
      have hn : r ≠ t := he.ne
      exact h.zero (hp.raise _ _ he) (hf.fixed _ _ hr ht hn)
        (by rw [opposite_row]; exact hf.fixed _ _ ht hr hn.symm)
    exact outside (support h hs hf.support) _ _ ht
  intro r
  by_cases hr : J r
  · exact h _ _ 2 (hp.weight r) (by rw [hf.determinant _ hr])
      (by rw [opposite_row,hf.determinant _ hr,map_ofNat])
  exact h _ _ 0 (hp.weight r) (by rw [outside hf.support _ _ hr,zero_smul])
    (by rw [opposite_row,outside hf.support _ _ hr,map_zero,zero_smul])

include hJ in
theorem principal_line (hn : p ≠ 0) (hp : Highest p χ) (hs : Supported J p)
    (hf : Relative J f) : UniqueLine f p :=
  fun _ hw ↦ unique hp (inherited hJ hw hp hs hf) hn

end BMSZ.Theory.SiegelSymmetric
