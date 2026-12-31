import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreSignedMap

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- Shifted unitary paintings give the same nonempty fibres. -/
theorem mixed_labels (h : μ.colLens = glRaw ν.colLens bs) :
    ∃ π : SignFixed μ pq → Shifted ν bs.sum pq,
      Function.Surjective π ∧
        ∀ (F : SignFixed μ pq) (E : Shifted ν bs.sum pq),
          F.val.val ∈ support (shiftedSigns ν bs.sum pq E).val.val bs ↔ π F = E := by
  classical
  obtain ⟨π, hπ, he⟩ := mixed_signed_map h pq
  let e := shiftedSigns ν bs.sum pq
  refine ⟨e.symm ∘ π, e.symm.surjective.comp hπ, ?_⟩
  intro F E
  change F.val.val ∈ support (e E).val.val bs ↔ e.symm (π F) = E
  rw [he F (e E)]
  constructor
  · intro h
    rw [h]
    exact e.symm_apply_apply E
  · intro h
    have h' := congrArg e h
    simpa using h'

end BMSZ.TypeA.Induction
