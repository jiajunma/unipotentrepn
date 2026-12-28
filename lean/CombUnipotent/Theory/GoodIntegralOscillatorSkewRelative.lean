import CombUnipotent.Theory.GoodIntegralOscillatorSkewUniqueness

/-! # Relative invariants on an initial set of rows -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer

namespace Skew

variable {ι : Type} [Fintype ι]

def Supported (J : ι → Prop) (p : Poly (Slot ι)) :=
  ∀ t : Point ι, ¬ J t.1 → ∀ u : Point ι, pderiv (t,u) p = 0 ∧ pderiv (u,t) p = 0

structure Relative (J : ι → Prop) (f : Poly (Slot ι)) : Prop where
  skew : Alternating f
  support : Supported J f
  fixed : ∀ r t : Point ι, J r.1 → J t.1 → r ≠ t → field (row r t) f = 0
  determinant : ∀ r : Point ι, J r.1 → field (row r r) f = f

variable {J : ι → Prop} {p f w : Poly (Slot ι)}

theorem outside (h : Supported J f) (r t : Point ι) (ht : ¬ J t.1) :
    field (row r t) f = 0 := by
  rw [field_row]
  simp only [fun u ↦ (h t ht u).1,fun u ↦ (h t ht u).2,zero_mul,Finset.sum_const_zero,zero_add]

theorem Joint.support (h : Joint f p w) (hp : Supported J p) (hf : Supported J f) :
    Supported J w := by
  intro t ht u
  exact ⟨h.unused (hp t ht u).1 (hf t ht u).1,h.unused (hp t ht u).2 (hf t ht u).2⟩

variable [LinearOrder ι] (hJ : ∀ i j, i < j → J j → J i)

include hJ in
theorem Relative.highest (hf : Relative J f) :
    Highest f (fun r ↦ if J r.1 then 1 else 0) := by
  refine ⟨hf.skew,?_,?_⟩
  · intro r t he
    by_cases ht : J t.1
    · exact hf.fixed _ _ (hJ _ _ he ht) ht (fun h ↦ he.ne (congrArg Prod.fst h))
    exact outside hf.support _ _ ht
  intro r
  split
  · rename_i h
    rw [hf.determinant r h,one_smul]
  rename_i h
  rw [outside hf.support _ _ h,zero_smul]

end Skew
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
