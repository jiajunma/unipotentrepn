import CombUnipotent.LeviExtension.PencilSliceLeft
import CombUnipotent.LeviExtension.PencilRankModel
import CombUnipotent.Analysis.IntegralCycleOrbitRanks
import CombUnipotent.Orbit.SignedRecognition

/-! # A fitted row type produces a typed slice with the required signature -/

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

/-- A fitted row type produces a typed slice with the required signature. -/
theorem pencil_rank_source (hr : RowType Q κ 0) (ht : T ∈ Q.p) (hc : HasColumns T xs) (hf : Fits Q T D) : ∃ Y : SYD, point Y = point D.unmark ∧ Typed κ Y ∧ sig Y = Q.gradingSignature ∧ cols Y = xs := by
  have hshape : HasShape D.unmark xs := Infinitesimal.shape_of_fit ht hc hf
  have htD : Typed κ D.unmark := by
    apply Graded.typed_rows (L := D.unmark) ht hr
    intro i
    rw [zero_add]
    exact Graded.fits_iff.mp hf i
  obtain ⟨Y, hcols, he, hy⟩ := pencil_slice_left htD hshape
  have hsig : sig Y = Q.gradingSignature :=
    (fc_sig_congr he).2.trans (Infinitesimal.signature_eq ht hc.nilpotent hf).symm
  exact ⟨Y, he, hy, hsig, hcols⟩

end BMSZ.Theory.LeviExtension.Effective
