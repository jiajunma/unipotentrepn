import CombUnipotent.Theory.JAMSOrbitGreatest

/-! # The linear maximum and the kernel of an arbitrary enveloping action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart

theorem linear_orbitIdeal {n : ℕ} {xs : DualPart} (h : Valid .A n xs) :
    orbitIdeal (orbitCharacter (linearChar n (linearValues xs))) = TypeAPacket.maximal (duflo
      Family.linear n) (linearChar n (linearValues xs)) := by
  have hg := linear_greatest (linearValues_valid h)
  rw [above_kernel _ (linear_fixed_kernel h)] at hg
  exact (orbitIdeal_greatest (linearChar n (linearValues xs))).unique hg

theorem killed_iff_orbitIdeal {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n)) {l : List ℤ}
    (hk : f.kernel n l = fixedKernel χ) {V : Type} [AddCommGroup V] [Module ℂ V] (d : f.U n →ₐ[ℂ]
    Module.End ℂ V) :
    Killed l d ↔ orbitIdeal (orbitCharacter χ) ≤ Annihilator.ideal d := by
  have hg := orbitIdeal_greatest χ
  rw [← above_kernel χ hk] at hg
  constructor
  · rintro ⟨I, hi, h⟩
    intro x hx
    exact Annihilator.mem.mpr (h x (hi.2 hg.1 (hg.2 hi.1) hx))
  · intro hi
    refine ⟨orbitIdeal (orbitCharacter χ), ?_, ?_⟩
    · refine ⟨hg.1, ?_⟩
      intro b hb h
      exact hg.2 hb
    · intro x hx
      exact Annihilator.mem.mp (hi hx)

end BMSZ.Theory.Paper.JAMS.Family
