import CombUnipotent.Howe.CentralColumns
import CombUnipotent.Howe.HarishDerived
import CombUnipotent.Theory.JAMSAdaptedExistence
import CombUnipotent.Theory.JAMSInvariantKernel

/-! # The stable radical at either extension of the invariant character -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace Paper.JAMS.Family UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
open Counting.Continuation
variable {f : Family} {n : ℕ}

open Analysis Analysis.RootDensity Analysis.SectionTen.InductionStep ClassicalGroup

theorem classical_signature (hc : classicalSize f n) :
    ∃ s : Signature, family s.kind = f ∧ s.dim = n := by
  rcases hc with rfl|⟨rfl,k,rfl⟩
  · by_cases h : n % 2 = 1
    · exact ⟨⟨.B,n,0,h⟩,rfl,rfl⟩
    · have e : n % 2 = 0 := by omega
      exact ⟨⟨.D,n,0,e⟩,rfl,rfl⟩
  · exact ⟨⟨.C,k,k,rfl⟩,rfl,rfl⟩

variable (hd : f = .linear ∨ classicalSize f n) (χ : TypeAPacket.Character (f.U n))

include hd in
theorem stable_le_maximal {I : TwoSidedIdeal (f.U n)} (hi : OverFixed χ I) :
    I ≤ TypeAPacket.maximal (duflo f n) χ := by
  rcases hd with rfl | hc
  · apply le_maximal χ hi.1
    intro z hz
    exact hi.2.1 ⟨z,rfl,by rw [linear_invariants_eq_center]; exact z.property,hz⟩
  obtain ⟨s,rfl,rfl⟩ := classical_signature hc
  obtain ⟨b,hb⟩ := adapted_exists s
  exact fixed_le_maximal (Paper.Howe.columnBasis hb) χ hi

include hd in
theorem stable_trace_vanishes (I : TwoSidedIdeal (f.U n)) (hi : OverFixed χ I)
    (u : f.U n) (hu : u ∈ I) : normalized χ u = 0 := by
  have hm := TypeAPacket.maximal_spec (duflo f n) χ
  exact trace_vanishes χ _ hm.1.1 hm.2 u (stable_le_maximal hd χ hi hu)

include hd in
theorem stable_radical : IsGreatest {I | OverFixed χ I} (stablePart (radical χ)) := by
  rw [radical_eq]
  let M := TypeAPacket.maximal (duflo f n) χ
  have hm := TypeAPacket.maximal_spec (duflo f n) χ
  refine ⟨⟨?_,?_,stablePart_stable M⟩,?_⟩
  · intro h
    exact hm.1.1 (top_unique (h ▸ stablePart_le M))
  · rintro _ ⟨z,rfl,hz,hχ⟩
    apply (mem_stablePart M z.val).mpr
    intro g
    rw [hz g]
    exact hm.2 z hχ
  intro I hI u hu
  exact (mem_stablePart M u).mpr fun g ↦ stable_le_maximal hd χ hI (hI.2.2 g u hu)

theorem stable_detected (u : f.U n) : u ∉ stablePart (radical χ) ↔
    ∃ g : f.fullGroup n, ∃ v, normalized χ (v*f.fullAction n g u) ≠ 0 := by
  simp only [mem_stablePart,mem_radical,not_forall]

end BMSZ.Theory.CentralTrace
