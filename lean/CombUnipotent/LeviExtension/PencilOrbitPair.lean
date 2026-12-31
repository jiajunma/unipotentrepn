import CombUnipotent.LeviExtension.WittGrading
import CombUnipotent.LeviExtension.WittMiddle

/-! # The restriction of Q.S gives an equivalence onto the opposite submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- The restriction of Q.S gives an equivalence onto the opposite submodule. -/
theorem pencil_orbit_pair : ∃ r : ↥E ≃ₗ[ℂ] ↥(opposite Q E), ∀ b : E, (r b : V) = Q.S b := by
  let f : ↥E →ₗ[ℂ] ↥(opposite Q E) :=
    { toFun := fun u =>
        ⟨Q.S (u : V), (opposite Q E).smul_mem _ ⟨u, u.prop, rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp }
  have hf_inj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    have hS : Q.S (u : V) = Q.S (v : V) := by
      exact congrArg (fun z : ↥(opposite Q E) => (z : V)) huv
    have h := congrArg (fun z : V => Q.S z) hS
    simpa only [Q.S_sq] using h
  have hfin : Module.finrank ℂ ↥E = Module.finrank ℂ ↥(opposite Q E) :=
    (opposite_dim Q E).symm
  have hf_surj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) hfin).mp hf_inj
  refine ⟨LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩, ?_⟩
  intro b
  rfl

end BMSZ.Theory.LeviExtension.Effective
