import CombUnipotent.Theory.DufloTransport

/-! # Duflo uniqueness across an algebra equivalence -/

namespace BMSZ.Theory.TypeAPacket
open BMSZ BMSZ.Theory BMSZ.Theory.TypeAPacket BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Family (pullCharacter pullCharacter_symm)

/-- Transport the existence and uniqueness statement on the full center. -/
theorem duflo_of_equiv {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (d : Duflo B) :
  Duflo A := by
  intro χ
  let ψ := pullCharacter e.symm χ
  have hh : pullCharacter e ψ = χ := pullCharacter_symm e χ
  let E := e.toRingEquiv.mapTwoSidedIdeal
  have h (I : TwoSidedIdeal B) :
      (IsCoatom (E.symm I) ∧ BMSZ.Theory.TypeAPacket.Over χ (E.symm I)) ↔
        (IsCoatom I ∧ BMSZ.Theory.TypeAPacket.Over ψ I) := by
    have a := over_comap_iff e ψ I
    rw [hh] at a
    exact and_congr (coatom_comap_iff e I) a
  obtain ⟨I, hi, u⟩ := d ψ
  refine ⟨E.symm I, (h I).mpr hi, ?_⟩
  intro K hk
  have hK := (h (E K)).mp (by rw [E.symm_apply_apply]; exact hk)
  exact E.injective (by rw [E.apply_symm_apply]; exact u _ hK)

end BMSZ.Theory.TypeAPacket
