import CombUnipotent.Theory.JAMSFullRealization
import CombUnipotent.Theory.JAMSFixedDifferences
import CombUnipotent.Theory.JAMSStableTests
import CombUnipotent.Theory.JAMSCentrality

/-! # The full invariant algebra lifts the fixed part of every stable quotient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem fixed_transfer {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {I J :
    TwoSidedIdeal (f.U n)} (hi : OverFixed χ I) (hj : OverFixed χ J) {z : f.U n} (hz : z ∈
    f.invariants n) (hiZ : z ∈ I) :
    z ∈ J := by
  let c : Subalgebra.center ℂ (f.U n) := ⟨z, fixed_central hz⟩
  have hχ : χ c = 0 := fixed_character_zero χ hi c hz hiZ
  apply hj.2.1
  exact ⟨c, rfl, hz, hχ⟩

theorem fixed_decomposition {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {I J :
    TwoSidedIdeal (f.U n)} (hi : OverFixed χ I) (hj : OverFixed χ J) {x y : f.U n} (hx : x ∈ I) (hy
    : y ∈ J) (he : x + y = 1) :
    ∃ z ∈ f.invariants n, x - z ∈ I ⊓ J := by
  have hK : ∀ g : f.fullGroup n, ∀ u ∈ (I ⊓ J).asIdeal.restrictScalars ℂ,
      f.fullAction n g u ∈ (I ⊓ J).asIdeal.restrictScalars ℂ := by
    intro g u hu
    change u ∈ I ⊓ J at hu
    change f.fullAction n g u ∈ I ⊓ J
    exact ⟨hi.2.2 g u hu.1, hj.2.2 g u hu.2⟩
  exact represented_lift ((I ⊓ J).asIdeal.restrictScalars ℂ) hK
    (represented_all x) (orbit_difference χ hi hj hx hy he)

theorem fixed_mod_ideal {f : Family} {n : ℕ} (K : TwoSidedIdeal (f.U n)) (hK : ∀ g : f.fullGroup n,
    ∀ u ∈ K, f.fullAction n g u ∈ K) (u : f.U n) (hu : ∀ g : f.fullGroup n, f.fullAction n g u - u
    ∈ K) :
    ∃ z ∈ f.invariants n, u - z ∈ K := by
  exact represented_lift (K.asIdeal.restrictScalars ℂ) hK (represented_all u) hu

end BMSZ.Theory.Paper.JAMS.Family
