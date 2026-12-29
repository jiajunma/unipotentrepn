import CombUnipotent.Theory.JAMSStablePart

/-! # The stable part, character restriction and orbit differences -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem mem_stablePart {f : Family} {n : ℕ} (I : TwoSidedIdeal (f.U n)) (x : f.U n) :
    x ∈ stablePart I ↔ ∀ g : f.fullGroup n, f.fullAction n g x ∈ I := by
  simp only [stablePart, TwoSidedIdeal.mem_iInf, TwoSidedIdeal.mem_comap]

theorem stablePart_le {f : Family} {n : ℕ} (I : TwoSidedIdeal (f.U n))  :
    stablePart I ≤ I := by
  intro x hx
  simp only [stablePart, TwoSidedIdeal.mem_iInf, TwoSidedIdeal.mem_comap] at hx
  specialize hx 1
  rw [map_one] at hx
  exact hx

theorem stablePart_stable {f : Family} {n : ℕ} (I : TwoSidedIdeal (f.U n)) (g : f.fullGroup n) (x :
    f.U n) (hx : x ∈ stablePart I) :
    f.fullAction n g x ∈ stablePart I := by
  simp only [stablePart, TwoSidedIdeal.mem_iInf, TwoSidedIdeal.mem_comap] at hx ⊢
  intro h
  have hx' := hx (h * g)
  rw [map_mul] at hx'
  exact hx'

theorem le_stablePart {f : Family} {n : ℕ} {I J : TwoSidedIdeal (f.U n)} (hs : ∀ g : f.fullGroup n,
    ∀ u ∈ I, f.fullAction n g u ∈ I) (hle : I ≤ J) :
    I ≤ stablePart J := by
  intro x hx
  simp only [stablePart, TwoSidedIdeal.mem_iInf, TwoSidedIdeal.mem_comap]
  intro g
  exact hle (hs g x hx)

end BMSZ.Theory.Paper.JAMS.Family
