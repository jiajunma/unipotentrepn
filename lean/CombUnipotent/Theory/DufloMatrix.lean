import CombUnipotent.Theory.DufloEquivalence
import CombUnipotent.Theory.JAMSDuflo

/-! # The selected primitive ideal in matrix coordinates -/

namespace BMSZ.Theory.TypeAPacket
open BMSZ BMSZ.Theory BMSZ.Theory.TypeAPacket BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Family (pullCharacter pullCharacter_symm)

/-- The order isomorphism carries the chosen ideal to the one over the transported character. -/
theorem maximal_comap {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (d : Duflo B) (χ : Character B) :
  BMSZ.Theory.TypeAPacket.maximal (duflo_of_equiv e d) (pullCharacter e χ) =
      e.toRingEquiv.mapTwoSidedIdeal.symm (BMSZ.Theory.TypeAPacket.maximal d χ) := by
  let a := duflo_of_equiv e d
  have h := maximal_spec d χ
  exact (a (pullCharacter e χ)).unique (maximal_spec a (pullCharacter e χ)) ⟨(coatom_comap_iff e _).mpr h.1, (over_comap_iff e χ _).mpr h.2⟩

/-- The matrix theorem applies in all dimensions through the specified algebra coordinates. -/
theorem matrix_duflo {A : Type} [Ring A] [Algebra ℂ A] (f : Family) (n : ℕ) (e : A ≃ₐ[ℂ] f.U n) :
  Duflo A := by
  exact duflo_of_equiv e (BMSZ.Theory.Paper.JAMS.Family.duflo f n)

end BMSZ.Theory.TypeAPacket
