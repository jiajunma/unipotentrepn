import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Unit powers give bijective scalar action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- Unit powers give bijective scalar action. -/
theorem lattice_parameter_unit (h : ∀ (a : A) (x : M), a • x = γ a • x) (hu : IsUnit (γ t)) : ∀ c : Submonoid.powers t, IsUnit (algebraMap A (Module.End A M) (c : A)) := by
  intro c
  obtain ⟨n, hn⟩ := c.property
  have hcn : (c : A) = t ^ n := by
    first
    | exact hn
    | exact hn.symm
  let F : Module.End A M := algebraMap A (Module.End A M) (c : A)
  change IsUnit F
  rw [Module.End.isUnit_iff]
  have hF (z : M) : F z = γ (c : A) • z := by
    dsimp [F]
    exact h (c : A) z
  have hb : IsUnit (γ (c : A)) := by
    rw [hcn, map_pow]
    exact hu.pow n
  rcases hb with ⟨u, hu'⟩
  let G : M → M := fun z => (↑(u⁻¹) : B) • z
  have hGF (z : M) : G (F z) = z := by
    dsimp [G]
    rw [hF z, ← hu', smul_smul]
    simp
  have hFG (z : M) : F (G z) = z := by
    rw [hF (G z)]
    dsimp [G]
    rw [← hu', smul_smul]
    simp
  constructor
  · intro x y hxy
    have hxy' := congrArg G hxy
    rw [hGF x, hGF y] at hxy'
    exact hxy'
  · intro z
    exact ⟨G z, hFG z⟩

end BMSZ.Theory.LeviExtension.Effective
