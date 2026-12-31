import CombUnipotent.LeviExtension.LatticeParameterUnit
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # The t-action has zero kernel on every submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- The t-action has zero kernel on every submodule. -/
theorem lattice_parameter_regular (h : ∀ (a : A) (x : M), a • x = γ a • x) (hu : IsUnit (γ t)) (P : Submodule A M) (x : ↥P) (hx : t • x = 0) : x = 0 := by
  have hxM : t • (x : M) = 0 := by
    simpa using congrArg (fun z : ↥P => (z : M)) hx
  have hγ : γ t • (x : M) = 0 := by
    rw [← h t (x : M)]
    exact hxM
  obtain ⟨u, hu'⟩ := hu
  have hw : (↑(u⁻¹) : B) * γ t = 1 := by
    rw [← hu']
    simp
  have hm : (x : M) = 0 := by
    calc
      (x : M) = (1 : B) • (x : M) := (one_smul B _).symm
      _ = ((↑(u⁻¹) : B) * γ t) • (x : M) := by rw [hw]
      _ = (↑(u⁻¹) : B) • (γ t • (x : M)) := by rw [mul_smul]
      _ = 0 := by rw [hγ, smul_zero]
  apply Subtype.ext
  simpa using hm

end BMSZ.Theory.LeviExtension.Effective
