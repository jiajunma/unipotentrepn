import CombUnipotent.Orbit.Eigenflag.CayleyConjugation

/-! # A linear lift of all orbit directions and the moving matrix -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {D A H L : Module.End ℂ V} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

/-- Source coordinates consist of the orbit direction and
one independent scalar. -/
abbrev Parameters (C : ClassicalSpace V) (T : Module.End ℂ V) :=
  orbit_directions C T × ℂ

def lifts_directions (C : ClassicalSpace V) (T : Module.End ℂ V)
    (d : Parameters C T →ₗ[ℂ] Module.End ℂ V) : Prop :=
  ∀ y, d y ∈ C.g ∧ ⁅d y,T⁆ = y.1.val

omit [FiniteDimensional ℂ V] in
theorem lift_directions (C : ClassicalSpace V) (T : Module.End ℂ V) :
    ∃ d, lifts_directions C T d := by
  let l := (LinearMap.mulRight ℂ T - LinearMap.mulLeft ℂ T) ∘ₗ C.g.subtype
  let j : C.g →ₗ[ℂ] orbit_directions C T :=
    l.codRestrict _ (fun x ↦ mem_directions.mpr ⟨x,x.prop,rfl⟩)
  have hj : Function.Surjective j := by
    intro x
    obtain ⟨D,hd,he⟩ := mem_directions.mp x.prop
    exact ⟨⟨D,hd⟩,Subtype.ext he.symm⟩
  obtain ⟨u,hu⟩ := j.exists_rightInverse_of_surjective (range_eq_top.mpr hj)
  exact ⟨C.g.subtype ∘ₗ u ∘ₗ LinearMap.fst ℂ _ _,fun y ↦
    ⟨(u y.1).prop,congrArg Subtype.val (DFunLike.congr_fun hu y.1)⟩⟩

/-- The matrix in the isometric family before taking its
displacement from the basepoint. -/
def moving_matrix (T H : Module.End ℂ V)
    (d : Parameters C T →ₗ[ℂ] Module.End ℂ V) (y : Parameters C T) :=
  conjugated (motion d y) (T + y.2 • H)

omit [FiniteDimensional ℂ V] in
theorem moving_matrix_zero (H : Module.End ℂ V)
    (d : Parameters C T →ₗ[ℂ] Module.End ℂ V) : moving_matrix T H d 0 = T := by
  rw [moving_matrix,conjugated,motion_zero,Ring.inverse_one,one_mul,mul_one,
    Prod.snd_zero,zero_smul,add_zero]

end BMSZ.Orbit.Eigenflag
