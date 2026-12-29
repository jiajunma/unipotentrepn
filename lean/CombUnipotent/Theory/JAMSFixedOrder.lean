import CombUnipotent.Theory.JAMSStableTests
import CombUnipotent.Theory.JAMSDuflo
import CombUnipotent.Theory.JAMSFullGroupTests

/-! # Nonemptiness, sums and the union of stable ideals over a character -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory

theorem stable_sup {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {I J : TwoSidedIdeal
    (f.U n)} (hi : OverFixed χ I) (hj : OverFixed χ J) (hp : I ⊔ J ≠ ⊤) :
    OverFixed χ (I ⊔ J) := by
  refine ⟨hp, ?_, ?_⟩
  · intro x hx
    exact (le_sup_left : I ≤ I ⊔ J) (hi.2.1 hx)
  · intro g x hx
    rw [TwoSidedIdeal.mem_sup] at hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    rw [← hab, map_add, TwoSidedIdeal.mem_sup]
    exact ⟨f.fullAction n g a, hi.2.2 g a ha,
      f.fullAction n g b, hj.2.2 g b hb, rfl⟩

theorem fixed_union {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) (h : ∃ I, OverFixed χ
    I) (hs : ∀ I J, OverFixed χ I → OverFixed χ J → OverFixed χ (I ⊔ J)) :
    ∃ M, IsGreatest {I | OverFixed χ I} M := by
  obtain ⟨K, hK⟩ := h
  let S : Set (f.U n) := {x | ∃ I, OverFixed χ I ∧ x ∈ I}
  let M : TwoSidedIdeal (f.U n) :=
    TwoSidedIdeal.mk' S
      (by
        exact ⟨K, hK, K.zero_mem⟩)
      (by
        intro x y hx hy
        obtain ⟨I, hi, hxI⟩ := hx
        obtain ⟨J, hj, hyJ⟩ := hy
        refine ⟨I ⊔ J, hs I J hi hj, ?_⟩
        exact TwoSidedIdeal.mem_sup.mpr ⟨x, hxI, y, hyJ, rfl⟩)
      (by
        intro x hx
        obtain ⟨I, hi, hxI⟩ := hx
        exact ⟨I, hi, I.neg_mem hxI⟩)
      (by
        intro x y hy
        obtain ⟨I, hi, hyI⟩ := hy
        exact ⟨I, hi, I.mul_mem_left x y hyI⟩)
      (by
        intro x y hx
        obtain ⟨I, hi, hxI⟩ := hx
        exact ⟨I, hi, I.mul_mem_right x y hxI⟩)
  have hm : ∀ x, x ∈ M ↔ ∃ I, OverFixed χ I ∧ x ∈ I := by
    intro x
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hM : OverFixed χ M := by
    refine ⟨?_, ?_, ?_⟩
    · intro htop
      have hone : (1 : f.U n) ∈ M := M.one_mem_iff.mpr htop
      obtain ⟨I, hi, h1⟩ := (hm 1).mp hone
      exact hi.1 (I.one_mem_iff.mp h1)
    · intro x hx
      exact (hm x).mpr ⟨K, hK, hK.2.1 hx⟩
    · intro g u hu
      obtain ⟨I, hi, huI⟩ := (hm u).mp hu
      exact (hm _).mpr ⟨I, hi, hi.2.2 g u huI⟩
  refine ⟨M, ?_⟩
  refine ⟨hM, ?_⟩
  intro I hI u hu
  exact (hm u).mpr ⟨I, hI, hu⟩

theorem over_fixed_iff {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {l : List ℤ} (hk :
    f.kernel n l = fixedKernel χ) (I : TwoSidedIdeal (f.U n)) :
    Over l I ↔ OverFixed χ I := by
  rw [over_iff_full, hk] <;> rfl

theorem fixed_nonempty {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n))  :
    ∃ I, OverFixed χ I := by
  let M := TypeAPacket.maximal (duflo f n) χ
  have hm := TypeAPacket.maximal_spec (duflo f n) χ
  refine ⟨stablePart M, ?_, ?_, stablePart_stable M⟩
  · intro h
    apply hm.1.1
    exact top_unique (h ▸ stablePart_le M)
  · intro x hx
    obtain ⟨z, rfl, hzfixed, hzχ⟩ := hx
    change z.val ∈ stablePart M
    apply (mem_stablePart M z.val).mpr
    intro g
    rw [hzfixed g]
    exact hm.2 z hzχ

end BMSZ.Theory.Paper.JAMS.Family
