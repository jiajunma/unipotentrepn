import CombUnipotent.Unitary.MatrixBijection
import CombUnipotent.Unitary.Erase
import CombUnipotent.Unitary.ReadFlag
import CombUnipotent.CountingProof.AEnumerate
import CombUnipotent.Unitary.MixedFibreLabels

noncomputable section
namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD
open Representative
open scoped Classical

variable {μ ν : YoungDiagram} {bs : DualPart} {pq a : Signs}

/-- The painting correspondence respects the same partition. -/
theorem mixed_paintings (h : μ.colLens = glRaw ν.colLens bs) (pq : Signs) :
    ∃ π : UnitFixed μ pq → Shifted ν bs.sum pq,
      Function.Surjective π ∧
        ∀ F E,
          (unitaryFixedEquiv μ pq F).val.val ∈
              support (shiftedSigns ν bs.sum pq E).val.val bs ↔
            π F = E := by
  obtain ⟨π', hsurj, hiff⟩ := mixed_labels (pq := pq) h
  refine ⟨π' ∘ ⇑(unitaryFixedEquiv μ pq), hsurj.comp (unitaryFixedEquiv μ pq).surjective, ?_⟩
  intro F E
  exact hiff (unitaryFixedEquiv μ pq F) E

end BMSZ.TypeA.Induction
