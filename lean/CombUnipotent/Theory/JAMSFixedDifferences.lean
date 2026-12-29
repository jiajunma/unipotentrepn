import CombUnipotent.Theory.JAMSStablePart

/-! # Restriction of scalars and differences modulo the intersection -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem fixed_character_zero {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {I :
    TwoSidedIdeal (f.U n)} (hi : OverFixed χ I) (z : Subalgebra.center ℂ (f.U n)) (hf : z.val ∈
    f.invariants n) (hz : z.val ∈ I) :
    χ z = 0 := by
  let t := z - algebraMap ℂ (Subalgebra.center ℂ (f.U n)) (χ z)
  have htχ : χ t = 0 := by
    dsimp only [t]
    rw [map_sub, χ.commutes]
    exact sub_self _
  have htf : t.val ∈ f.invariants n := by
    exact (f.invariants n).sub_mem hf ((f.invariants n).algebraMap_mem (χ z))
  have ht : t.val ∈ I := hi.2.1 ⟨t, rfl, htf, htχ⟩
  have hs : algebraMap ℂ (f.U n) (χ z) ∈ I := by
    have h := I.sub_mem hz ht
    change z.val - (z.val - algebraMap ℂ (f.U n) (χ z)) ∈ I at h
    rwa [sub_sub_cancel] at h
  by_contra hne
  have hone := I.mul_mem_left (algebraMap ℂ (f.U n) ((χ z)⁻¹)) _ hs
  rw [← map_mul, inv_mul_cancel₀ hne, map_one] at hone
  exact hi.1 (I.one_mem_iff.mp hone)

theorem orbit_difference {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {I J :
    TwoSidedIdeal (f.U n)} (hi : OverFixed χ I) (hj : OverFixed χ J) {x y : f.U n} (hx : x ∈ I) (hy
    : y ∈ J) (he : x + y = 1) (g : f.fullGroup n) :
    f.fullAction n g x - x ∈ I ⊓ J := by
  have hI : f.fullAction n g x - x ∈ I :=
    I.sub_mem (hi.2.2 g x hx) hx
  have hmap : f.fullAction n g x + f.fullAction n g y = 1 := by
    rw [← map_add, he, map_one]
  have hd : f.fullAction n g x - x = y - f.fullAction n g y := by
    have h₁ := eq_sub_of_add_eq hmap
    have h₂ := eq_sub_of_add_eq he
    calc
      f.fullAction n g x - x =
          (1 - f.fullAction n g y) - (1 - y) := congrArg₂ (· - ·) h₁ h₂
      _ = y - f.fullAction n g y := by abel
  have hJ : f.fullAction n g x - x ∈ J := by
    rw [hd]
    exact J.sub_mem hy (hj.2.2 g y hy)
  exact ⟨hI, hJ⟩

end BMSZ.Theory.Paper.JAMS.Family
