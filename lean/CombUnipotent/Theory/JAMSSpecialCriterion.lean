import CombUnipotent.Theory.JAMSLinearAnnihilator
import CombUnipotent.Theory.JAMSDifferentialUnique

/-! # The special action criterion with the actual maximal annihilator -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis.SectionTen.InductionStep

theorem specialA_iff_annihilator {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {X : Action G} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X d) (hs :
    spansLie Family.linear m) (xs : DualPart) :
    SpecialA m xs X ↔ Valid .A n xs ∧ X.Simple ∧ TypeACW m X d ∧ Annihilator.ideal d =
      TypeAPacket.maximal (duflo Family.linear n) (linearChar n (linearValues xs)) := by
  rw [specialA_iff_differential hd hs xs]
  constructor
  · rintro ⟨hv, hx, hc, h⟩
    letI : Nontrivial X.V := hx.1
    exact ⟨hv, hx, hc, (linear_killed_iff (linearValues_valid hv) d).mp h⟩
  · rintro ⟨hv, hx, hc, h⟩
    letI : Nontrivial X.V := hx.1
    exact ⟨hv, hx, hc, (linear_killed_iff (linearValues_valid hv) d).mpr h⟩

theorem specialA_iff_maximal_character {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G →
    Mat n} {X : Action G} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X
    d) (hs : spansLie Family.linear m) (xs : DualPart) :
    SpecialA m xs X ↔ Valid .A n xs ∧ X.Simple ∧ TypeACW m X d ∧ Infinitesimal d
      (Subalgebra.center ℂ (Family.linear.U n)).val (linearChar n (linearValues xs)) ∧ IsCoatom
      (Annihilator.ideal d) := by
  rw [specialA_iff_differential hd hs xs]
  constructor
  · rintro ⟨hv, hx, hc, h⟩
    letI : Nontrivial X.V := hx.1
    exact ⟨hv, hx, hc, (linear_annihilator_iff (linearValues_valid hv) d).mp h⟩
  · rintro ⟨hv, hx, hc, h⟩
    letI : Nontrivial X.V := hx.1
    exact ⟨hv, hx, hc, (linear_annihilator_iff (linearValues_valid hv) d).mpr h⟩

theorem specialA_iff_exists_maximal {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat
    n} {X : Action G} (xs : DualPart) :
    SpecialA m xs X ↔ Valid .A n xs ∧ X.Simple ∧ ∃ d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V,
      TypeACW m X d ∧ Differentiates m X d ∧ Infinitesimal d (Subalgebra.center ℂ
      (Family.linear.U n)).val (linearChar n (linearValues xs)) ∧ IsCoatom (Annihilator.ideal d)
      := by
  constructor
  · rintro ⟨hv, hx, d, hc, hd, h⟩
    letI : Nontrivial X.V := hx.1
    exact ⟨hv, hx, d, hc, hd, (linear_annihilator_iff (linearValues_valid hv) d).mp h⟩
  · rintro ⟨hv, hx, d, hc, hd, hinf, hco⟩
    letI : Nontrivial X.V := hx.1
    exact ⟨hv, hx, d, hc, hd, (linear_annihilator_iff (linearValues_valid hv) d).mpr ⟨hinf, hco⟩⟩

end BMSZ.Theory.Paper.JAMS.Family
