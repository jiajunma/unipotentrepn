import CombUnipotent.MYD.StarMarkFibre
import CombUnipotent.MYD.TypedTwist

/-! # Compatibility of (9.30) with the exact-width ordinary fibres -/

namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {xs : DualPart} {E : ILS}

/-- Choose the unique prescribed length without changing any marked row. -/
theorem normalizeMarked (hs : HasShape E.unmark xs) :
    ∃ F : ILS, F.marked = E.marked ∧ cols F.unmark = xs := by
  induction xs generalizing E with
  | nil =>
    have hp := Quaternionic.point_of_no_rows (Quaternionic.shape_step.mp hs).1
    refine ⟨[],ILS.marked_eq.mpr ?_,rfl⟩
    intro i
    have hv : E.signedRows i = (0,0) := point_eq.mp hp i
    rw [ILS.signedRows_eq,Prod.mk.injEq] at hv
    change ((0,0) : ℤ × ℤ) = E.markedRows i
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := Quaternionic.shape_step.mp hs
    rw [← show ILS.unmark E.tail = E.unmark.tail by cases E <;> rfl] at ht
    obtain ⟨F,hf,hc⟩ := ih ht
    have hp : ILS.marked (mark E :: F) = E.marked := by
      apply ILS.marked_eq.mpr
      rintro (_|i)
      · rfl
      · change F.markedRows i = _
        rw [ILS.marked_eq.mp hf]
        cases E <;> rfl
    refine ⟨_,hp,?_⟩
    have he := congrArg forgetPoint hp
    rw [forgetPoint_eq,forgetPoint_eq,unmark_cons] at he
    rw [unmark_cons,cols,rows_congr he,hc,hx,first_cons]

/-- The ordinary exact-width enumeration and the row-function definition
give literally the same subset of the group of integral cycles. -/
theorem markedFibre_ordinary (γ : RootType) (xs : DualPart) (z : Signs) :
    markedFibre (ordinary γ) xs z = BMSZ.MarkedCount.Fibre γ xs z := by
  ext c
  constructor
  · rintro ⟨E,ht,hs,hz,rfl⟩
    obtain ⟨F,hf,hc⟩ := normalizeMarked hs
    refine ⟨F,(typed_iff_validFor _ _).mp ((typed_congr hf _).mpr ht),hc,?_,?_⟩
    · rw [ILS.of_pad sign_pad hf,unmark_sig,hz]
      rfl
    · simp [ACResult.realize,generator,hf]
  · rintro ⟨E,ht,hc,hz,rfl⟩
    refine ⟨E,(typed_iff_validFor _ _).mpr ht,fun i ↦ by rw [hc],?_,?_⟩
    · simpa [unmark_sig,intPair,Prod.ext_iff] using hz
    · simp [ACResult.realize,generator]

theorem markedFibre_bv (γ : RootType) (xs : DualPart) (z : Signs) :
    markedFibre (ordinary γ) (DualPart.bvCols xs γ) z = DualPart.DiagramFibre xs γ z := by
  rw [markedFibre_ordinary,BMSZ.MarkedCount.fibre_bv]

end BMSZ.Orbit.MYD
