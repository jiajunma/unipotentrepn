import CombUnipotent.LeviExtension.PencilRankTarget
import CombUnipotent.LeviExtension.PencilRankZero
import CombUnipotent.LeviExtension.PencilRankModel
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Orbit.SignedRecognition

/-! # Support points admit targets and nonpoints give a zero contradiction -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Analysis
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis.SectionTen.Moment.Cycle
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    (O : OrbitRanks V xs) (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly V) N] [IsScalarTower ℂ (Poly V) N]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {κ : Kind} {v : SYD.Point}
    {T : End ℂ V} {D : ILS} {Y : SYD}

/-- Support points admit targets and nonpoints give a zero contradiction. -/
theorem pencil_rank_rank (hr : RowType Q κ 0) :
    SYD.Over κ xs Q.gradingSignature (pencilRankCycle (orbitRanks Q xs) N) := by
  classical
  have htarget : ∀ (w : SYD.Point), w ∈ (orbitRanks Q xs).points →
      ∃ Z : SYD, point Z = w ∧ Typed κ Z ∧
        sig Z = Q.gradingSignature ∧ cols Z = xs := by
    intro w hwO
    obtain ⟨ht, hc, E, hFit, hEpoint⟩ :=
      representative_spec (orbitRanks_mem.mp hwO)
    have hTyped : Typed κ E.unmark := by
      apply Graded.typed_rows (L := E.unmark) ht hr
      intro i
      rw [zero_add]
      exact Graded.fits_iff.mp hFit i
    have hShape : HasShape E.unmark xs :=
      Infinitesimal.shape_of_fit ht hc hFit
    have hsig : Q.gradingSignature = sig E.unmark :=
      Infinitesimal.signature_eq ht hc.nilpotent hFit
    obtain ⟨Z, hZcols, hZpoint, hZtyped⟩ :=
      pencil_slice_left hTyped hShape
    exact ⟨Z, hZpoint.trans hEpoint, hZtyped,
      (fc_sig_congr hZpoint).2.trans hsig.symm, hZcols⟩
  unfold SYD.Over
  intro w hw
  by_cases hwO : w ∈ (orbitRanks Q xs).points
  · exact htarget w hwO
  · have hzero := pencil_rank_zero (orbitRanks Q xs) N hwO
    have hne : (pencilRankCycle (orbitRanks Q xs) N) w ≠ 0 :=
      Finsupp.mem_support_iff.mp hw
    exact (hne hzero).elim

end BMSZ.Theory.LeviExtension.Effective
