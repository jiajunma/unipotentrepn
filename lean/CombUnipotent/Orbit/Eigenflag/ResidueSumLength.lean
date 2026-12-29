import CombUnipotent.Orbit.Eigenflag.ResidueLocalLength

/-! # Generic length of a finite sum of reduced components -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open BMSZ.AC.Orbit

variable {R L M N : Type} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A product of r copies of the reduced component has
length r at its generic point. -/
theorem residue_sum_length (p : Ideal R) [p.IsPrime] (r : ℕ) :
    Module.length (Localization.AtPrime p)
      (LocalizedModule p.primeCompl (Fin r → R ⧸ p)) = r := by
  induction r with
  | zero =>
    rw [Nat.cast_zero, Module.length_eq_zero_iff]
    refine ⟨fun x y ↦ ?_⟩
    induction x, y using LocalizedModule.induction_on₂ with
    | _ a b s t =>
      rw [Subsingleton.elim a 0,Subsingleton.elim b 0,LocalizedModule.zero_mk,
        LocalizedModule.zero_mk]
  | succ r ih =>
    let f : (Fin r → R ⧸ p) →ₗ[R] (Fin (r+1) → R ⧸ p) :=
      { toFun := fun x ↦ Fin.cons 0 x
        map_add' := by
          intro x y
          ext i : 1
          cases i using Fin.cases <;> simp
        map_smul' := by
          intro a x
          ext i : 1
          cases i using Fin.cases <;> simp }
    let g : (Fin (r+1) → R ⧸ p) →ₗ[R] R ⧸ p := LinearMap.proj 0
    have hf : Function.Injective f := by
      intro x y h
      funext i
      simpa [f] using congrFun h i.succ
    have hg : Function.Surjective g := fun y ↦ ⟨fun _ ↦ y,rfl⟩
    have he : Function.Exact f g := by
      intro x
      constructor
      · intro hx
        refine ⟨fun i ↦ x i.succ,?_⟩
        funext i
        cases i using Fin.cases
        · exact (show x 0 = 0 from hx).symm
        · simp [f]
      · rintro ⟨y,rfl⟩
        rfl
    rw [localized_length_add p.primeCompl f g hf hg he, ih,residue_local_length,
      Nat.cast_succ]

end BMSZ.Orbit.Eigenflag
