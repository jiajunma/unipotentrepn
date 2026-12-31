import CombUnipotent.LeviExtension.PencilRankSource
import CombUnipotent.LeviExtension.PencilRankModel
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Orbit.SignedRecognition

/-! # Membership in the orbit ranks yields a fitted representative and hence the required sliced SYD -/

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

/-- Membership in the orbit ranks yields a fitted representative and hence the required sliced SYD. -/
theorem pencil_rank_target (hr : RowType Q κ 0) (hv : v ∈ (orbitRanks Q xs).points) :
    ∃ Y : SYD, point Y = v ∧ Typed κ Y ∧ sig Y = Q.gradingSignature ∧ cols Y = xs := by
  have hv' := orbitRanks_mem.mp hv
  obtain ⟨ht, hc, D, hf, he⟩ := representative_spec hv'
  have hshape : HasShape D.unmark xs := Infinitesimal.shape_of_fit ht hc hf
  have htD : Typed κ D.unmark :=
    Graded.typed_rows (L := D.unmark) ht hr (by
      intro i
      rw [zero_add]
      exact Graded.fits_iff.mp hf i)
  obtain ⟨Y, hcols, hpoint, htyped⟩ := pencil_slice_left htD hshape
  have hsigY : sig Y = sig D.unmark := (fc_sig_congr hpoint).2
  have hsigD : sig D.unmark = Q.gradingSignature :=
    (Infinitesimal.signature_eq ht hc.nilpotent hf).symm
  exact ⟨Y, hpoint.trans he, htyped, hsigY.trans hsigD, hcols⟩

end BMSZ.Theory.LeviExtension.Effective
