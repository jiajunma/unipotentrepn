import CombUnipotent.Theory.JAMSCharacterTransport
import CombUnipotent.Theory.CentralDuflo

/-! # Transport of central kernels and maximal proper ideals -/

namespace BMSZ.Theory.TypeAPacket
open BMSZ BMSZ.Theory BMSZ.Theory.TypeAPacket BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Family (pullCharacter pullCharacter_symm)

/-- Pullback of a full central character commutes with inverse image of ideals. -/
theorem over_comap_iff {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (χ : Character B) (I : TwoSidedIdeal B) :
  Over (pullCharacter e χ) (e.toRingEquiv.mapTwoSidedIdeal.symm I) ↔ Over χ I := by
  constructor
  · intro h z hz
    let x := (Subalgebra.centerCongr e).symm z
    have hx : pullCharacter e χ x = 0 := by
      change χ (Subalgebra.centerCongr e ((Subalgebra.centerCongr e).symm z)) = 0
      rw [AlgEquiv.apply_symm_apply]
      exact hz
    have hm := (TwoSidedIdeal.mem_comap (f := e.toRingEquiv) (I := I) (x := x.val)).mp (h x hx)
    change (Subalgebra.centerCongr e ((Subalgebra.centerCongr e).symm z)).val ∈ I at hm
    rwa [AlgEquiv.apply_symm_apply] at hm
  · intro h z hz
    exact (TwoSidedIdeal.mem_comap (f := e.toRingEquiv) (I := I) (x := z.val)).mpr (h (Subalgebra.centerCongr e z) hz)

/-- An algebra equivalence preserves maximality among proper two-sided ideals. -/
theorem coatom_comap_iff {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (I : TwoSidedIdeal B) :
  IsCoatom (e.toRingEquiv.mapTwoSidedIdeal.symm I) ↔ IsCoatom I := by
  exact e.toRingEquiv.mapTwoSidedIdeal.symm.isCoatom_iff I

end BMSZ.Theory.TypeAPacket
