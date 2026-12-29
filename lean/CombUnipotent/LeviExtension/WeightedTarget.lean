import CombUnipotent.LeviExtension.PositiveSums

/-! # The coefficientwise upper bounds and the numerical inequality in Theorem 10.2 -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen BMSZ.Orbit BMSZ.Orbit.SYD
open scoped Classical

open BMSZ.Orbit.MYD _root_.ILS BMSZ.Cayley.KS
open scoped Fibres

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

/-- From the two upper estimates to a bound on the weak class for
each individual second quotient. Both determinant choices remain. -/
theorem weak_target_upper (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : Signs × Bool → MarkedCycle) (b : Signs × Bool → SYD.Cycle)
    (h₁ : ∀ i ∈ tests s xs.sum, 0 ≤ a i ∧ a i ≤ formula s xs q i.1 (source v i.2))
    (h₂ : ∀ i ∈ tests s xs.sum, b i ≤ forget (secondMap s xs q i.1 (a i))) :
    ∀ i ∈ tests s xs.sum, b i ≤ target s xs q v i := by
  intro i hi
  have hu : Bounds s xs q i.1 (source v i.2) (a i) (secondMap s xs q i.1 (a i)) :=
    ⟨(h₁ i hi).1,(h₁ i hi).2,le_rfl⟩
  obtain ⟨hp,hr,hs⟩ := test_data h.part h.star_even hv hi
  have e := hu.compare h.good h.part h.size h.row hp hr hs
  exact (h₂ i hi).trans (Finsupp.mapDomain_mono (f := forgetPoint) e.1)

/-- The numerical hypothesis gives (10.6) on the weak total.
The predicted side uses just the signed diagram calculation. -/
theorem weighted_weak_total (h : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : Signs × Bool → MarkedCycle) (b : Signs × Bool → SYD.Cycle)
    (h₁ : ∀ i ∈ tests s xs.sum, 0 ≤ a i ∧ a i ≤ formula s xs q i.1 (source v i.2))
    (h₂ : ∀ i ∈ tests s xs.sum, b i ≤ forget (secondMap s xs q i.1 (a i)))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤
        orbit_weight w (∑ i ∈ tests s xs.sum, b i)) :
    ∑ i ∈ tests s xs.sum, b i = doubleFactor s • InducedWeak s xs q v := by
  refine positive_total w (fun p _ ↦ hw p) ?_ e
  apply (Finset.sum_le_sum (weak_target_upper h hv a b h₁ h₂)).trans_eq
  rw [sum_target,prop_10_5_formula h.good h.part h.size h.row h.star_even hv]
  rfl

end BMSZ.Theory.LeviExtension
