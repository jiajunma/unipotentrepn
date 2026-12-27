import CombUnipotent.MYD.GoodFibreLift

/-! # Goodness of the second lift and positivity of (9.30)

All columns are read as row functions with terminal zeros. In particular
the intermediate orbit can have fewer than two nonzero columns.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
variable {s : Kind} {xs : DualPart} {p q : Signs} {v w : MarkedCycle}

/-- The second target signature in Section 10.1. -/
def finalSig (s : Kind) (xs : DualPart) (q : Signs) : Signs :=
  q + eqPair (kappa s xs.sum (q.1+q.2))

theorem total_even_star (hs : quaternionic s) (hr : RowOK s p) : (p.1+p.2)%2 = 0 := by
  cases s <;> simp [quaternionic,RowOK,oddFree,bothEven] at hs hr <;> omega

theorem finalSig_valid (hq : RowOK s.dual q) (hp : p.1+p.2 = xs.sum)
    (hr : RowOK s p) : RowOK s.dual (finalSig s xs q) := by
  have he (hs : quaternionic s) : kappa s xs.sum (q.1+q.2) % 2 = 0 := by
    have ho := total_even_star hs hr
    rw [hp] at ho
    exact kappa_even hs ho (total_even_star (by rwa [quaternionic_dual]) hq)
  cases s <;> simp [finalSig,RowOK,Kind.dual,oddFree,quaternionic,eqPair,bothEven] at hq he ⊢ <;>
    omega

/-- The second descent has the original orbit, including the short cases. -/
theorem middle_mem (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hp : p.1+p.2 = xs.sum) (hw : w ∈ fibreSpan s xs p) :
    w ∈ fibreSpan s.dual.dual
      (DualPart.momentDescent (doubledOrbit s xs (q.1+q.2)) (p.1+p.2)) p := by
  rw [dual_dual, hp, h.doubled_descent hs]
  apply mem_fibreSpan
  intro x hx
  obtain ⟨E,ht,he,hz,hx'⟩ := fibreSpan_support hw x hx
  exact ⟨E,ht,fun i ↦ (he i).trans (getD_pad xs i).symm,hz,hx'⟩

theorem second_good (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) (hq : RowOK s.dual q) (hp : p.1+p.2 = xs.sum)
    (hr : RowOK s p) (hw : w ∈ fibreSpan s xs p) :
    let ys := doubledOrbit s xs (q.1+q.2)
    let t := finalSig s xs q
    formula s.dual ys p t w = liftMap s.dual t w ∧
      formula s.dual ys p t w ∈ fibreSpan s.dual ys t := by
  intro ys t
  have hg : Good s.dual ys (p.1+p.2) := by rw [hp]; exact h.doubled_good hs
  have he : t.1+t.2 = ys.sum := by
    dsimp only [ys,t,finalSig,eqPair,Prod.fst_add,Prod.snd_add]
    rw [h.doubled_size hs hn]
    omega
  exact formula_good hg (h.induced hs hn).valid he (finalSig_valid hq hp hr)
    (middle_mem h hs hp hw)

/-- The program form of Lemma 10.4, uniformly for the six types. -/
theorem liftMap_second (h : Sources s xs (q.1+q.2) q v)
    (hp : p.1+p.2 = xs.sum) (hr : RowOK s p)
    (hw : 0 < w) (hle : w ≤ liftMap s p v) :
    0 < liftMap s.dual (finalSig s xs q) w := by
  have ord (γ : RootType) (he : s = ordinary γ) : 0 < liftMap s.dual (finalSig s xs q) w := by
    subst s
    have hb (h' : oddFree (ordinary γ) = false) : p.1 = p.2 := by
      simpa [RowOK,h'] using hr
    rw [liftMap_ordinary] at hle
    rw [← ordinary_dual γ,liftMap_ordinary]
    exact lemma_10_4_ordinary h hp hb hw hle
  cases s with
  | B => exact ord .Bplus rfl
  | D => exact ord .D rfl
  | C => exact ord .C rfl
  | M => exact ord .M rfl
  | Cstar | Dstar => exact lemma_10_4_star h rfl hp hw hle

/-- Lemma 10.4 for the corrected diagram formulas at both stages. The
second target is the induced orbit of Lemma 10.3. -/
theorem lemma_10_4_formula (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) (hq : RowOK s.dual q) (hp : p.1+p.2 = xs.sum)
    (hr : RowOK s p) (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hw : 0 < w) (hle : w ≤ formula s xs q p v) :
    let ys := doubledOrbit s xs (q.1+q.2)
    let t := finalSig s xs q
    0 < formula s.dual ys p t w ∧ formula s.dual ys p t w ∈ fibreSpan s.dual ys t := by
  obtain ⟨hf,hm⟩ := formula_good h hs hp hr hv
  obtain ⟨hk,hm'⟩ := second_good h hs hn hq hp hr (subcycle_mem hm hw.le hle)
  refine ⟨?_,hm'⟩
  rw [hk]
  rw [hf] at hle
  exact liftMap_second (sources_of_descent h hs hv) hp hr hw hle

end BMSZ.Orbit.MYD
