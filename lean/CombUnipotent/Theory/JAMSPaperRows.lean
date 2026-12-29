import CombUnipotent.Theory.JAMSPaperSpecial

/-! # The canonical annihilator test at the original smooth action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Family
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.Symplectic.Two BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit
open DualPart BMSZ.Counting.ComplexGroups

theorem typeA_ideal_iff {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (m : G → Mat n) (xs :
    DualPart) (X : Action G) (F : ∀ _ : SmoothA X, ∃! D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V,
    Differentiates m X D) :
    SpecialA m xs X ↔ PaperA m xs X F := by
  have t := typeA_category_iff (X := X) (m := m) F (fun D ↦ Killed (linearValues xs) D)
  constructor
  · rintro ⟨ho, hs, hd⟩
    obtain ⟨h, hg, hl, hk⟩ := t.mp hd
    exact ⟨ho, hs, h, hg, hl, (linear_orbitIdeal_iff ho _).mp hk⟩
  · rintro ⟨ho, hs, h, hg, hl, hk⟩
    exact ⟨ho, hs, t.mpr ⟨h, hg, hl, (linear_orbitIdeal_iff ho _).mpr hk⟩⟩

theorem classical_ideal_iff (s : Signature) (xs : DualPart) (X : Action (standardGroup s).G) :
    SpecialClassical s xs X ↔ PaperClassical s xs X := by
  constructor
  · intro H
    have ho := H.1
    have hd := H.2.1
    have hcw := H.2.2.1
    have hs := H.2.2.2.1
    refine ⟨ho, hd, hs, (classical_genuine_iff X).mp H.2.2.2.2.1, ?_⟩
    refine ⟨hcw, ?_⟩
    intro b hb
    obtain ⟨_, _, _, _, _, D, hD, hk⟩ := (specialClassical_at_basis hb xs X).mp H
    rw [classical_derived_unique hb (X := X) hcw.toSmoothModerate hD] at hk
    exact (signature_orbitIdeal_iff ho hd _).mp hk
  · intro H
    have ho := H.1
    have hd := H.2.1
    have hs := H.2.2.1
    have hg := H.2.2.2.1
    obtain ⟨hcw, ha⟩ := H.2.2.2.2
    obtain ⟨b, hb⟩ := adapted_exists s
    refine (specialClassical_at_basis hb xs X).mpr ⟨ho, hd, hcw, hs, (classical_genuine_iff X).mpr hg, ?_⟩
    refine ⟨classicalDerived hb (X := X) hcw.toSmoothModerate,
      classical_derived_test hb (X := X) hcw.toSmoothModerate, ?_⟩
    exact (signature_orbitIdeal_iff ho hd _).mpr (ha b hb)

end BMSZ.Theory.Paper.JAMS
