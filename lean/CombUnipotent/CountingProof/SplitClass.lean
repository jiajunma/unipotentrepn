import CombUnipotent.CountingProof.OrientedClass

/-! # Uniqueness of the split space in Counting §6.3

Isomorphisms respect the original structures of §6.1. In the two
general linear cases use an intertwiner of the conjugate-linear maps.
For the other eight labels splitness fixes the two indices, and the
orientation adjustment supplies the requested map in the symmetric cases.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis BMSZ.TypeA.Induction Module Roots

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

namespace UnitaryData

theorem dimension (A : UnitaryData V) :
    (A.form.indices ⊤).1 + (A.form.indices ⊤).2 = finrank ℂ V := by
  have h := A.form.index_rank ⊤
  rw [A.regular.rad, finrank_bot, add_zero, finrank_top] at h
  exact h

theorem split_class (A : UnitaryData V) (D : UnitaryData W)
    (ha : HermitianSplit A.form) (hd : HermitianSplit D.form)
    (he : finrank ℂ V = finrank ℂ W) : ∃ e, Isometry.Preserves A.form D.form e := by
  rw [hermitianSplit_iff A.regular] at ha
  rw [hermitianSplit_iff D.regular] at hd
  rw [Isometry.classify A.regular D.regular]
  have hv := A.dimension
  have hw := D.dimension
  exact Prod.ext (by omega) (by omega)

end UnitaryData

theorem ClassicalData.split_class {s : Kind} (A : ClassicalData s V) (D : ClassicalData s W)
    (ha : A.toFormSpace.Split) (hd : D.toFormSpace.Split) (he : finrank ℂ V = finrank ℂ W) :
    ∃ e, A.Preserves D e := by
  rw [A.classify D]
  have hp := (A.toFormSpace.split_iff.mp ha).1
  have hq := (D.toFormSpace.split_iff.mp hd).1
  have hv := A.dimension
  have hw := D.dimension
  exact Prod.ext (by omega) (by omega)

/-- Isomorphisms of the structures of Counting §6.1, including the top
wedge whenever the form is symmetric. -/
def Preserves : (f : Family) → Space V f → Space W f → (V ≃ₗ[ℂ] W) → Prop
  | .AR => fun X Y e ↦ Intertwines X.J Y.J e.toLinearMap
  | .AH => fun X Y e ↦ Intertwines X.J Y.J e.toLinearMap
  | .A => fun X Y ↦ Isometry.Preserves X.form Y.form
  | .cover => fun X Y ↦ Isometry.Preserves X.form Y.form
  | .classical _ => fun X Y ↦ X.Preserves Y

/-- The assertion following Remark 6.8. Both implications include dimension zero. -/
theorem split_class (f : Family) (X : Space V f) (Y : Space W f)
    (hx : Split f X) (hy : Split f Y) :
    (∃ e, Preserves f X Y e) ↔ finrank ℂ V = finrank ℂ W := by
  refine ⟨fun ⟨e, _⟩ ↦ e.finrank_eq, fun h ↦ ?_⟩
  cases f with
  | AR | AH => exact X.square.equiv Y.square h
  | A | cover => exact UnitaryData.split_class X Y hx hy h
  | classical s => exact ClassicalData.split_class X Y hx hy h

end BMSZ.Counting.Standard
