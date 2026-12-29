import CombUnipotent.Symmetric.MarkedCartanJordan
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # A single eigenbasis for all semisimple elements of the Cartan subalgebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

theorem common_basis {ι : Type*} (f : ι → End K V) (hs : ∀ i, (f i).IsSemisimple)
    (hc : ∀ i j, Commute (f i) (f j)) :
    ∃ B : Basis (Fin (finrank K V)) K V, ∀ i j, ∃ a : K, f i (B j) = a • B j := by
  let S : Set V := {v | ∀ i, ∃ a : K, f i v = a • v}
  have he : ⊤ ≤ Submodule.span K S := by
    apply le_trans (b := ⨆ χ : ι → K, ⨅ i, (f i).maxGenEigenspace (χ i))
    · exact (iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
        f (fun i j _ ↦ hc i j) (fun i ↦ iSup_maxGenEigenspace_eq_top (f i))).ge
    · apply iSup_le
      intro χ v hv
      apply Submodule.subset_span
      intro i
      rw [Submodule.mem_iInf] at hv
      have hi := hv i
      rw [(isFinitelySemisimple_iff_isSemisimple.mpr (hs i)).maxGenEigenspace_eq_eigenspace] at hi
      exact ⟨χ i, mem_eigenspace_iff.mp hi⟩
  let B := Basis.ofSpan he
  let e := B.indexEquiv (Module.finBasis K V)
  refine ⟨B.reindex e, fun i j ↦ ?_⟩
  rw [Basis.reindex_apply]
  exact (Basis.ofSpan_subset he ⟨e.symm j, rfl⟩ : B (e.symm j) ∈ S) i

variable (H : LieSubalgebra K (End K V)) [H.IsCartanSubalgebra]

theorem parts_basis :
    ∃ B : Basis (Fin (finrank K V)) K V, ∀ a ∈ H, a.IsSemisimple →
      ∀ i, ∃ c : K, a (B i) = c • B i := by
  let f : {a : End K V // a ∈ H ∧ a.IsSemisimple} → End K V := Subtype.val
  obtain ⟨B, h⟩ := common_basis f (fun i ↦ i.property.2)
    (fun i j ↦ semisimple_central H i.property.1 i.property.2 j.property.1)
  exact ⟨B, fun a ha hs ↦ h ⟨a, ha, hs⟩⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
