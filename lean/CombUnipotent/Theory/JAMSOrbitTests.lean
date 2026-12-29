import CombUnipotent.Theory.JAMSOrbitAnnihilation

/-! # Annihilation by the fixed ideal at the original orbit and size -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart

theorem linear_orbitIdeal_iff {n : ℕ} {xs : DualPart} (h : Valid .A n xs) {V : Type} [AddCommGroup
    V] [Module ℂ V] (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) :
    Killed (linearValues xs) d ↔ orbitIdeal (orbitCharacter (linearChar n (linearValues xs))) ≤
      Annihilator.ideal d := by
  exact killed_iff_orbitIdeal (linearChar n (linearValues xs)) (linear_fixed_kernel h) d

theorem signature_orbitIdeal_iff {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) {V : Type} [AddCommGroup V] [Module
    ℂ V] (d : (family s.kind).U s.dim →ₐ[ℂ] Module.End ℂ V) :
    Killed (Neutral.values xs) d ↔ orbitIdeal (orbitCharacter (classicalChar (family s.kind)
      s.dim (Neutral.values xs))) ≤ Annihilator.ideal d := by
  exact killed_iff_orbitIdeal
    (classicalChar (family s.kind) s.dim (Neutral.values xs))
    (signature_kernel_character ho hd) d

end BMSZ.Theory.Paper.JAMS.Family
