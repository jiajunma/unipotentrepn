import CombUnipotent.Homogeneous.GenericFrame

/-! # The frame for all geometric points over a minimal component -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {ι μ : Type*} [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A L]
variable (π : A →ₐ[K] B) (p : PrimeSpectrum A)
  [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]

/-- The family of all geometric lifts is closed under conjugation. -/
theorem closed_lifts :
    ClosedLifts (fun x : {φ : B →ₐ[K] L // Above π φ} ↦ x.val) p := by
  intro y σ
  have hs (a : A) : σ (algebraMap A L a) = algebraMap A L a := by
    rw [IsScalarTower.algebraMap_apply A p.asIdeal.ResidueField L,σ.commutes]
  let z : B →ₐ[K] L :=
    { σ.toRingEquiv.toRingHom.comp y.val.toRingHom with
      commutes' := by
        intro k
        change σ (y.val (algebraMap K B k)) = algebraMap K L k
        rw [← π.commutes k,y.property]
        exact (hs _).trans ((y.property _).symm.trans (by rw [π.commutes,y.val.commutes])) }
  have hz : Above π z := by
    intro a
    change σ (y.val (π a)) = _
    rw [y.property,hs]
  exact ⟨⟨z,hz⟩,fun _ ↦ rfl⟩

variable [Algebra.FiniteType K B] [IsScalarTower K A L] [IsAlgClosed L]
  [IsGalois p.asIdeal.ResidueField L] [Fintype ι] [DecidableEq ι]

theorem lift_frame (hp : p.asIdeal ∈ minimalPrimes A) (hi : Function.Injective π)
    (D : {φ : B →ₐ[K] L // Above π φ} → {φ : B →ₐ[K] L // Above π φ} → Matrix ι ι L)
    (hd : FibreCocycle D) (he : SeparatedColumns (fun x ↦ x.val) D) :
    ∃ U : Matrix ι ι B, (∀ x y, D x y * U.map y.val = U.map x.val) ∧
      ∀ x : {φ : B →ₐ[K] L // Above π φ}, (U.map x.val).det ≠ 0 := by
  obtain ⟨z,hz⟩ := generic_point (L := L) p hp π
    (fun _ h ↦ (hi (h.trans (map_zero π).symm)).symm ▸ p.asIdeal.zero_mem)
  exact generic_frame _ π (fun x ↦ x.property) p D (closed_lifts π p) hd he ⟨z,hz⟩

end BMSZ.Homogeneous
