import CombUnipotent.Homogeneous.SecondCut

/-! # The signed doubling datum above every first incidence in Lemma 10.4 -/

noncomputable section
namespace BMSZ.Homogeneous
open BMSZ.Orbit SYD
open scoped Classical

variable {xs : DualPart} {F E : SYD} {b : Analysis.Kind} {n : ℕ} {q : Signs}
  (hg : Good b xs n) (hp : Partition (orthogonal b) xs) (hn : 2 ≤ xs.sum)
  (ht : Typed b F) (hf : HasShape F xs)
  (hq : q.1 + q.2 = n) (hd : sig F.tail ≤ q)

include hg hp in
theorem one_naive :
    n = xs.tail.sum ∨ xs.sum = (doubledOrbit b xs n).tail.sum := by
  cases ho : orthogonal b
  · exact Or.inr (second_naive hg hp (Or.inl ho))
  · exact Or.inl (hg.naive (Or.inl ho))

include hg hp hn ht hf hq hd in
theorem second_diagram : SecondDiagram b xs n q F := by
  by_cases h : orthogonal b = false ∨ quaternionic b
  · exact above_naive hg hp hn ht hf hq hd h
  have ho : orthogonal b := by
    cases ho : orthogonal b
    · exact False.elim (h (Or.inl ho))
    · rfl
  exact above_cut hg hp hn ht hf hq hd ho (fun hh ↦ h (Or.inr hh))

include hg hp hn ht hf in
theorem second_of_descent (he : Descends F E) (hs : (sig E).1 + (sig E).2 = n) :
    SecondDiagram b xs n (sig E) F :=
  second_diagram hg hp hn ht hf hs (le_of_add he.cut.sign)

end BMSZ.Homogeneous
