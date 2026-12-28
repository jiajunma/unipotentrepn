import CombUnipotent.Theory.SiegelSymmetricHighest

/-! # Relative determinant of weight two on an initial symmetric block -/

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

def Supported (J : ι → Prop) (p : Poly (Slot ι)) :=
  ∀ t : ι, ¬ J t → ∀ u : ι, pderiv (t,u) p = 0 ∧ pderiv (u,t) p = 0

structure Relative (J : ι → Prop) (f : Poly (Slot ι)) : Prop where
  sym : Symmetric f
  support : Supported J f
  fixed : ∀ r t : ι, J r → J t → r ≠ t → field (row r t) f = 0
  determinant : ∀ r : ι, J r → field (row r r) f = (2:ℂ) • f

variable {J : ι → Prop} {p f w : Poly (Slot ι)}

theorem outside (h : Supported J f) (r t : ι) (ht : ¬ J t) :
    field (row r t) f = 0 := by
  rw [field_row]
  simp only [fun u ↦ (h t ht u).1,fun u ↦ (h t ht u).2,zero_mul,Finset.sum_const_zero,zero_add]

theorem support (h : Joint f p w) (hp : Supported J p) (hf : Supported J f) :
    Supported J w := by
  intro t ht u
  exact ⟨h.unused (hp t ht u).1 (hf t ht u).1,h.unused (hp t ht u).2 (hf t ht u).2⟩

variable [LinearOrder ι] (hJ : ∀ i j, i < j → J j → J i)

include hJ in
theorem Relative.highest (hf : Relative J f) :
    Highest f (fun r ↦ if J r then 2 else 0) := by
  refine ⟨hf.sym,?_,?_⟩
  · intro r t he
    by_cases ht : J t
    · exact hf.fixed _ _ (hJ _ _ he ht) ht he.ne
    exact outside hf.support _ _ ht
  intro r
  split
  · rename_i h
    rw [hf.determinant r h]
  rename_i h
  rw [outside hf.support _ _ h,zero_smul]

end BMSZ.Theory.SiegelSymmetric
