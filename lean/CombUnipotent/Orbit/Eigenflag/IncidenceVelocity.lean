import CombUnipotent.Orbit.Eigenflag.Stabilizer

/-! # Tangent triples for the moving eigenflag incidence -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {w : P →ₗ[ℂ] V ⧸ P}

/-- Tangent of the flag in the Grassmannian. -/
def plane_velocity (P : Submodule ℂ V) :
    Module.End ℂ V →ₗ[ℂ] (P →ₗ[ℂ] V ⧸ P) where
  toFun D := P.mkQ ∘ₗ D ∘ₗ P.subtype
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [FiniteDimensional ℂ V] in
theorem zero_plane_velocity :
    plane_velocity P D = 0 ↔ P.map D ≤ P := by
  constructor
  · intro he
    rintro _ ⟨u,hu,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero P).mp (DFunLike.congr_fun he ⟨u,hu⟩)
  · intro hs
    ext u
    exact (Submodule.Quotient.mk_eq_zero P).mpr (hs ⟨_,u.prop,rfl⟩)

/-- A tangent triple consists of the matrix velocity, the scalar
velocity and the Grassmannian velocity. The equations are imposed
in an infinitesimally isometric frame for the moving flag. -/
def incidence_velocity (C : ClassicalSpace V) (T : Module.End ℂ V) (P : Submodule ℂ V)
    (A : Module.End ℂ V) (a : ℂ) (w : P →ₗ[ℂ] V ⧸ P) : Prop :=
  ∃ D ∈ C.g, w = plane_velocity P D ∧ frame_motion C P T (A - ⁅D,T⁆) a

/-- The actual linearized incidence consists of the parameter
direction and the simultaneous conjugation directions. -/
theorem incidence_velocity_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hh : parameter_direction C P H) :
    incidence_velocity C T P A a w ↔
      ∃ D ∈ C.g, A = ⁅D,T⁆ + a • H ∧ w = plane_velocity P D := by
  unfold incidence_velocity
  simp only [frame_motion_iff hp hk h₂ he ht hc hP hh]
  constructor
  · rintro ⟨D,hd,rfl,F,hf,hs,heq⟩
    refine ⟨D+F,C.g.add_mem hd hf,?_,?_⟩
    · rw [sub_eq_iff_eq_add.mp heq,Ring.lie_def,Ring.lie_def,Ring.lie_def,add_mul,mul_add]
      abel
    · rw [map_add,zero_plane_velocity.mpr hs,add_zero]
  · rintro ⟨D,hd,rfl,rfl⟩
    refine ⟨D,hd,rfl,0,C.g.zero_mem,?_,?_⟩
    · rw [Submodule.map_zero]
      exact bot_le
    · simp [Ring.lie_def]

end BMSZ.Orbit.Eigenflag
