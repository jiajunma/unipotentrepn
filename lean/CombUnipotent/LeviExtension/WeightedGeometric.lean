import CombUnipotent.LeviExtension.PositiveSums
import CombUnipotent.Homogeneous.DoublingStep

/-! # The numerical test for two applications of geometric lifting -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen BMSZ.Orbit BMSZ.Orbit.SYD
open scoped Classical

open BMSZ.Cayley.KS BMSZ.AC BMSZ.Homogeneous
open scoped Fibres

variable {I : Type} (S : Finset I) (A D : I → LiftClasses)
  (L : ∀ i, (A i).B.K →+ (D i).B.K)
variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

/-- A single weighted lower estimate suffices for the two chains in
(10.2) through (10.7). The actual stabilizer groups may differ. -/
theorem weighted_second
    (h₁ : ∀ i ∈ S, (A i).Upper ∧ 0 ≤ (A i).integral)
    (h₂ : ∀ i ∈ S, (D i).Upper ∧ (D i).predicted = L i (A i).integral)
    (hL : ∀ i ∈ S, Monotone (L i) ∧ Detects (A i) (D i) (L i))
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (∑ i ∈ S, (D i).weak (L i (A i).predicted)) ≤
      orbit_weight w (∑ i ∈ S, (D i).weak (D i).integral)) :
    ∀ i ∈ S, (A i).Agree ∧ (D i).Agree := by
  apply AC.second_comparison S A D L h₁ h₂ hL
  refine positive_total w (fun p _ ↦ hw p) (Finset.sum_le_sum fun i hi ↦ ?_) e
  apply AC.weak_mono
  apply (h₂ i hi).1.le.trans
  rw [(h₂ i hi).2]
  exact (hL i hi).1 (h₁ i hi).1.le

/-- For an actual geometric doubling step Lemma 10.4 gives detection
on the interval where it is used. -/
theorem weighted_geometric
    (h : ∀ i ∈ S, DoublingStep (A i) (D i) (L i))
    (h₁ : ∀ i ∈ S, (A i).Upper ∧ 0 ≤ (A i).integral)
    (h₂ : ∀ i ∈ S, (D i).Upper)
    (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (e : orbit_weight w (∑ i ∈ S, (D i).weak (L i (A i).predicted)) ≤
      orbit_weight w (∑ i ∈ S, (D i).weak (D i).integral)) :
    ∀ i ∈ S, (A i).Agree ∧ (D i).Agree :=
  weighted_second S A D L h₁ (fun i hi ↦ ⟨h₂ i hi,(step_detects (h i hi)).1⟩)
    (fun i hi ↦ (step_detects (h i hi)).2) w hw e

/-- Real weights for compact type growth, with the lower bound written
as a sum of the individual weighted contributions. -/
theorem _root_.BMSZ.Homogeneous.geometric_comparison_of_weight
    (h : ∀ i ∈ S, DoublingStep (A i) (D i) (L i))
    (h₁ : ∀ i ∈ S, (A i).Upper ∧ 0 ≤ (A i).integral)
    (h₂ : ∀ i ∈ S, (D i).Upper)
    (w : SYD.Point → ℝ) (hw : ∀ p, 0 < w p)
    (e : (∑ i ∈ S, orbit_weight w ((D i).weak (L i (A i).predicted))) ≤
      ∑ i ∈ S, orbit_weight w ((D i).weak (D i).integral)) :
    ∀ i ∈ S, (A i).Agree ∧ (D i).Agree :=
  weighted_geometric S A D L h h₁ h₂ w hw (by rwa [map_sum,map_sum])

end BMSZ.Theory.LeviExtension
