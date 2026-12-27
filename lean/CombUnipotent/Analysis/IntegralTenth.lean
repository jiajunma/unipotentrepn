import CombUnipotent.Analysis.IntegralMarked

/-! # Equality of the two cycles in Construction §10.2 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

variable {s : Kind} {xs : DualPart} {p q : Signs} {v w x : MarkedCycle}

/-- Signatures and possible determinant translates of the input. -/
def tests (s : Kind) (N : ℕ) : Finset (Signs × Bool) :=
  if oddFree s then (signatures s N) ×ˢ {false}
  else {eqPair (N/2)} ×ˢ (if s = .Dstar then {false} else {false,true})

def source (v : MarkedCycle) (b : Bool) : MarkedCycle :=
  if b then linearTwist (-1) (-1) v else v

def target (s : Kind) (xs : DualPart) (q : Signs) (v : MarkedCycle)
    (i : Signs × Bool) := twiceFormula s xs q i.1 (source v i.2)

theorem sum_target (s : Kind) (xs : DualPart) (q : Signs) (v : MarkedCycle) :
    ∑ i ∈ tests s xs.sum, target s xs q v i = collect s xs.sum (twiceFormula s xs q) v := by
  cases s <;> simp [target,tests,source,oddFree,collect,LinearMap.sum_apply]

theorem test_data (hs : Partition (orthogonal s) xs) (he : quaternionic s → xs.sum % 2 = 0)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    {i : Signs × Bool} (hi : i ∈ tests s xs.sum) :
    i.1.1+i.1.2 = xs.sum ∧ RowOK s i.1 ∧
    source v i.2 ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q := by
  obtain ⟨a,b⟩ := i
  by_cases ho : oddFree s
  · rw [tests,ite_eq_left ho,Finset.mem_product,Finset.mem_singleton] at hi
    obtain ⟨ha,rfl⟩ := hi
    obtain ⟨ht,hr⟩ := mem_signatures.mp ha
    exact ⟨ht,by simpa only [RowOK,ho,ite_true] using hr,hv⟩
  have hu : xs.sum % 2 = 0 := by
    by_cases hq : quaternionic s
    · exact he hq
    have hd : orthogonal s = false := by cases s <;> simp_all [oddFree,orthogonal,quaternionic]
    have hp := hs.parity
    rw [hd] at hp
    exact pair_sum_even hp
  rw [tests,ite_eq_right ho,Finset.mem_product,Finset.mem_singleton] at hi
  obtain ⟨rfl,hb⟩ := hi
  refine ⟨by dsimp [eqPair]; omega,by simp [RowOK,ho,eqPair],?_⟩
  cases b
  · exact hv
  · exact det_mem (by cases s <;> simp_all [oddFree,Kind.dual]) hv

/-- The conclusion of (10.6)–(10.7) on the integral marked cycle group.
The geometric inputs are the two upper bounds and the actual weak
induction identity. Proposition 10.5 and Lemma 10.4 are proved internally. -/
theorem equality (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) (hq : RowOK s.dual q) (he : quaternionic s → xs.sum % 2 = 0)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a b : Signs × Bool → MarkedCycle)
    (hb : ∀ i ∈ tests s xs.sum, Bounds s xs q i.1 (source v i.2) (a i) (b i))
    (ht : (∑ i ∈ tests s xs.sum, forget (b i)) =
      doubleFactor s • inductionMap s.dual (kappa s xs.sum (q.1+q.2)) (forget v)) :
    ∀ i ∈ tests s xs.sum, a i = formula s xs q i.1 (source v i.2) ∧
      b i = secondMap s xs q i.1 (a i) := by
  have hc (i) (hi : i ∈ tests s xs.sum) :=
    (hb i hi).compare h hs hn hq (test_data hs he hv hi).1 (test_data hs he hv hi).2.1
      (test_data hs he hv hi).2.2
  have hd : (∑ i ∈ tests s xs.sum, total (b i)) =
      ∑ i ∈ tests s xs.sum, IntegralCycle.degree (target s xs q v i) := by
    simp only [total,LinearMap.comp_apply]
    rw [← map_sum,ht,← map_sum,sum_target,prop_10_5_formula h hs hn hq he hv]
  have hm (i) (hi : i ∈ tests s xs.sum) :
      total (b i) ≤ IntegralCycle.degree (target s xs q v i) := total_strict.monotone (hc i hi).1
  intro i hi
  exact (hc i hi).2 ((Finset.sum_eq_sum_iff_of_le hm).mp hd i hi)

end BMSZ.Analysis.SectionTen
