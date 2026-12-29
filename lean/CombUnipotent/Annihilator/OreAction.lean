import CombUnipotent.Annihilator.OreConstruction
import CombUnipotent.Annihilator.Quotients

/-! # The module localized at powers of a root vector -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module OreLocalization
open scoped Classical

namespace OrePowers
variable {A : Type} [Ring A]
variable [Algebra ℂ A]

/-- Localization is allowed to kill every vector of the module. -/
theorem localization (f : A) [OreSet (Submonoid.powers f)] (M : Fibre A) :
    ∃ (N : Fibre A) (t : Denominators f M N), Function.Surjective (N.d f) ∧
      ∀ x, t.loc x = 0 ↔ ∃ n : ℕ, ((M.d f)^n) x = 0 := by
  let _ : Module A M.V := Module.compHom M.V M.d.toRingHom
  let _ : IsScalarTower ℂ A M.V := IsScalarTower.of_algebraMap_smul fun c v ↦ by
    change M.d (algebraMap ℂ A c) v = c • v
    rw [M.d.commutes]
    rfl
  let N := differentiated A (OreLocalization (Submonoid.powers f) M.V)
  let loc : M.V →ₗ[ℂ] N.V := {
    toFun := fun x ↦ x /ₒ (1 : Submonoid.powers f)
    map_add' := fun x y ↦ OreLocalization.add_oreDiv.symm
    map_smul' := fun c x ↦ (OreLocalization.smul_oreDiv_one c x).symm }
  have hu : Function.Bijective (N.d f) := bijective (X := M.V) f
  have clear' (x : N.V) : ∃ (n : ℕ) (v : M.V), ((N.d f)^n) x = loc v := by
    obtain ⟨n,v,hv⟩ := clear (X := M.V) f x
    refine ⟨n,v,?_⟩
    rw [← map_pow]
    exact hv
  have hlin (a : A) (x : M.V) : loc (M.d a x) = N.d a (loc x) :=
    (OreLocalization.smul_oreDiv_one a x).symm
  refine ⟨N,⟨loc,hlin,hu.1,clear'⟩,hu.2,fun x ↦ ?_⟩
  simp only [← map_pow]
  exact torsion f x

theorem root_localization (D : LieData) (f : D.L) (n : ℕ)
    (hn : (LieAlgebra.ad ℂ D.L f)^n = 0) (M : Fibre D.U) :
    ∃ (N : Fibre D.U) (t : Denominators (D.gen f) M N),
      Function.Surjective (N.d (D.gen f)) ∧
      ∀ x, t.loc x = 0 ↔ ∃ k : ℕ, ((M.d (D.gen f))^k) x = 0 := by
  letI := root D f n hn
  exact localization _ M

end OrePowers

end BMSZ.Counting.Continuation.AV
