import CombUnipotent.LeviExtension.PencilSliceSign
import CombUnipotent.LeviExtension.PencilSliceWitness
import CombUnipotent.LeviExtension.PencilLimitOrbit
import CombUnipotent.Analysis.IntegralMarkOrbitClassification
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram
import CombUnipotent.Analysis.IntegralSplit

/-! # The doubled orbit gives a permitted slice witness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}

/-- The doubled orbit gives a permitted slice witness. -/
theorem pencil_slice_range (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs)
    (hn : 2 ≤ xs.sum)
    (hq : quaternionic ξ → xs.sum % 2 = 0 ∧ j % 2 = 0)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D) :
    ∃ Y : SYD, cols Y = momentDescent xs j ∧
      Permitted ξ.dual (kappa ξ xs.sum j) Y := by
  have htD : Typed ξ.dual D.unmark :=
    Graded.typed_rows (L := D.unmark) ht hr (by
      intro n
      rw [Nat.zero_add]
      exact Graded.fits_iff.mp hf n)
  have hshape : HasShape D.unmark
      (induce (orthogonal ξ.dual) (kappa ξ xs.sum j) (momentDescent xs j)) :=
    Infinitesimal.shape_of_fit ht hc hf
  obtain ⟨Y₀, he, htyped⟩ := pencil_slice_witness
    (k := kappa ξ xs.sum j) (o := orthogonal ξ.dual)
    (xs := momentDescent xs j) (F := D.unmark) (κ := ξ.dual)
    (pencil_double_projection h hp) hshape htD
  refine ⟨Y₀, he, ?_⟩
  exact SYD.permitted_of_good h hp.sorted hn htyped he hq

end BMSZ.Theory.LeviExtension.Effective
