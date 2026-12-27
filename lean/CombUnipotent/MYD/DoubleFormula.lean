import CombUnipotent.MYD.SecondLift

/-! # The four double-lift formulas with the actual intermediate orbit

Both stages use the orbit and signature data of the corrected (9.30).
In the C and M cases the determinant translate is taken before the first
lift. Only the final result is sent to the signed group.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
variable {s : Kind} {xs : DualPart} {p q : Signs} {v : MarkedCycle}

def twiceFormula (s : Kind) (xs : DualPart) (q p : Signs) : MarkedCycle →ₗ[ℤ] SYD.Cycle :=
  let ys := doubledOrbit s xs (q.1+q.2)
  forget.comp ((formula s.dual ys p (finalSig s xs q)).comp (formula s xs q p))

def twiceLiftMap (s : Kind) (t p : Signs) : MarkedCycle →ₗ[ℤ] SYD.Cycle :=
  forget.comp ((liftMap s.dual t).comp (liftMap s p))

theorem twiceFormula_eq (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) (hq : RowOK s.dual q) (hp : p.1+p.2 = xs.sum)
    (hr : RowOK s p) (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    twiceFormula s xs q p v = twiceLiftMap s (finalSig s xs q) p v := by
  obtain ⟨hf,hm⟩ := formula_good h hs hp hr hv
  have he := (second_good h hs hn hq hp hr hm).1
  simp only [twiceFormula, twiceLiftMap, LinearMap.comp_apply]
  rw [he,hf]

/-- The four ways of summing intermediate signatures in Proposition 10.5. -/
def collect (s : Kind) (N : ℕ) (f : Signs → MarkedCycle →ₗ[ℤ] SYD.Cycle) :
    MarkedCycle →ₗ[ℤ] SYD.Cycle :=
  let p := eqPair (N/2)
  match s with
  | .B | .D | .Cstar => ∑ a ∈ signatures s N, f a
  | .C | .M => f p + (f p).comp (linearTwist (-1) (-1))
  | .Dstar => f p

theorem collect_liftMap (s : Kind) (N : ℕ) (t : Signs) :
    collect s N (twiceLiftMap s t) = doubleMap s N t := by cases s <;> rfl

theorem det_mem (ho : s = .B ∨ s = .D) (hv : v ∈ fibreSpan s xs q) :
    linearTwist (-1) (-1) v ∈ fibreSpan s xs q := by
  unfold fibreSpan at hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨E,ht,hs,hq,rfl⟩ := h
    rw [twist_generator]
    exact fibreSpan_mem ⟨_,ht.twistBD ho _ _,by rwa [unmark_det],by rwa [unmark_det],rfl⟩
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ c hx

theorem collect_congr {f g : Signs → MarkedCycle →ₗ[ℤ] SYD.Cycle}
    (hs : Partition (orthogonal s) xs) (he : quaternionic s → xs.sum % 2 = 0)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (hf : ∀ a, a.1+a.2 = xs.sum → RowOK s a →
      ∀ w ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q, f a w = g a w) :
    collect s xs.sum f v = collect s xs.sum g v := by
  have h₁ (ho : oddFree s) :
      (∑ a ∈ signatures s xs.sum, f a) v = (∑ a ∈ signatures s xs.sum, g a) v := by
    rw [LinearMap.sum_apply,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨hz,ht⟩ := mem_signatures.mp ha
    exact hf a hz (by simpa only [RowOK,ho,ite_true] using ht) _ hv
  have h₂ (ho : oddFree s = false) :
      ∀ w ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q,
        f (eqPair (xs.sum/2)) w = g (eqPair (xs.sum/2)) w := by
    have hu : xs.sum % 2 = 0 := by
      by_cases hq : quaternionic s
      · exact he hq
      have hd : orthogonal s = false := by cases s <;> simp_all [oddFree,orthogonal,quaternionic]
      have hp := hs.parity
      rw [hd] at hp
      exact pair_sum_even hp
    exact hf _ (by dsimp [eqPair]; omega) (by simp [RowOK,ho,eqPair])
  cases s with
  | B | D | Cstar => exact h₁ rfl
  | Dstar => exact h₂ rfl _ hv
  | C | M =>
    simp only [collect,LinearMap.add_apply,LinearMap.comp_apply]
    rw [h₂ rfl _ hv,h₂ rfl _ (det_mem (by decide) hv)]

/-- Proposition 10.5 with corrected (9.31), (9.32) at both stages,
for an arbitrary integral combination in the source fibre. -/
theorem prop_10_5_formula (h : Good s xs (q.1+q.2)) (hs : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum) (hq : RowOK s.dual q) (he : quaternionic s → xs.sum % 2 = 0)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q) :
    collect s xs.sum (twiceFormula s xs q) v =
      doubleFactor s • inductionMap s.dual (kappa s xs.sum (q.1+q.2)) (forget v) := by
  rw [collect_congr (g := twiceLiftMap s (finalSig s xs q)) hs he hv
    (fun _ hp hr _ hw ↦ twiceFormula_eq h hs hn hq hp hr hw), collect_liftMap]
  exact prop_10_5_linear (sources_of_descent h hs hv) he

end BMSZ.Orbit.MYD
