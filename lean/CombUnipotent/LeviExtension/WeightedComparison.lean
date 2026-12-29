import CombUnipotent.LeviExtension.WeightedTarget

/-! # Theorem 10.2 from one numerical lower estimate -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen BMSZ.Orbit BMSZ.Orbit.SYD
open scoped Classical

open BMSZ.Orbit.MYD _root_.ILS BMSZ.Cayley.KS
open scoped Fibres

variable {s : Kind} {xs : DualPart} {q : Signs} {v : MarkedCycle}
variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

/-- In the ordinary convergence range, a single real or integer
weight gives the full comparison as soon as the corresponding
lower bound holds for the second quotients. -/
theorem weighted_theorem_10_2 (h : Setup s xs q) {μ : ℝ}
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a b : Signs × Bool → LiftClasses) (z : Signs × Bool → MarkedCycle)
    (h₁ : ∀ i ∈ tests s xs.sum, 0 < μ + (xs.sum : ℝ) - s.dual.nu (q.1+q.2 : ℕ) →
      (a i).Upper ∧ 0 ≤ z i ∧ z i ≤ formula s xs q i.1 (source v i.2) ∧
      (a i).weak (a i).integral = forget (z i) ∧
      (a i).weak (a i).predicted = forget (formula s xs q i.1 (source v i.2)))
    (h₂ : ∀ i ∈ tests s xs.sum,
      s.nu xs.sum - ((finalSig s xs q).1+(finalSig s xs q).2 : ℕ) <
        ((q.1+q.2 : ℕ) : ℝ) - s.nu xs.sum -
          loss s.delta (μ + xs.sum - s.dual.nu (q.1+q.2 : ℕ)) →
      (b i).Upper ∧ (b i).weak (b i).predicted = forget (secondMap s xs q i.1 (z i)))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (doubleFactor s • InducedWeak s xs q v) ≤
      orbit_weight w (∑ i ∈ tests s xs.sum, (b i).weak (b i).integral)) :
    ∀ i ∈ tests s xs.sum, (a i).Agree ∧ (b i).Agree := by
  have hd (i) (hi : i ∈ tests s xs.sum) :=
    h.convergence hμ (test_data h.part h.star_even hv hi).1
      (test_data h.part h.star_even hv hi).2.1
  have ha (i) (hi : i ∈ tests s xs.sum) := h₁ i hi (hd i hi).1
  have hb (i) (hi : i ∈ tests s xs.sum) := h₂ i hi (hd i hi).2.2.2
  exact LiftClasses.theorem_10_2 h hμ hv a b z h₁ h₂
    (weighted_weak_total h hv z (fun i ↦ (b i).weak (b i).integral)
      (fun i hi ↦ ⟨(ha i hi).2.1,(ha i hi).2.2.1⟩)
      (fun i hi ↦ (hb i hi).1.weak_le.trans_eq (hb i hi).2) w hw e)

end BMSZ.Theory.LeviExtension
