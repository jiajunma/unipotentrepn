import CombUnipotent.Orbit.Eigenflag.TangentEquations

/-! # The tangent subspace in matrix, scalar and flag coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {w : P →ₗ[ℂ] V ⧸ P}

/-- The complex tangent space to the orbit at T. -/
def orbit_directions (C : ClassicalSpace V) (T : Module.End ℂ V) :=
  C.g.map (LinearMap.mulRight ℂ T - LinearMap.mulLeft ℂ T)

omit [FiniteDimensional ℂ V] in
theorem mem_directions :
    A ∈ orbit_directions C T ↔ ∃ D ∈ C.g, A = ⁅D,T⁆ :=
  ⟨fun ⟨D,hd,h⟩ ↦ ⟨D,hd,h.symm⟩,fun ⟨D,hd,h⟩ ↦ ⟨D,hd,h.symm⟩⟩

/-- Tangent triples produced by conjugation and the parameter.
The next result identifies this linear subspace with the solutions
of all the flag and determinantal equations. -/
def tangent_space (C : ClassicalSpace V) (T : Module.End ℂ V) (P : Submodule ℂ V)
    (H : Module.End ℂ V) :
    Submodule ℂ (Module.End ℂ V × ℂ × (P →ₗ[ℂ] V ⧸ P)) :=
  let g := C.g.subtype ∘ₗ LinearMap.fst ℂ C.g ℂ
  let b := LinearMap.snd ℂ C.g ℂ
  range ((((LinearMap.mulRight ℂ T - LinearMap.mulLeft ℂ T) ∘ₗ g) + b.smulRight H).prod
    (b.prod (plane_velocity P ∘ₗ g)))

omit [FiniteDimensional ℂ V] in
theorem tangent_space_mem :
    (A,a,w) ∈ tangent_space C T P H ↔
      ∃ D ∈ C.g, A = ⁅D,T⁆ + a • H ∧ w = plane_velocity P D := by
  constructor
  · rintro ⟨⟨D,b⟩,h⟩
    change (⁅D.val,T⁆ + b • H,b,plane_velocity P D) = (A,a,w) at h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj h |>.imp_right (fun h ↦ Prod.mk.inj h)
    exact ⟨D,D.prop,rfl,rfl⟩
  · rintro ⟨D,hd,rfl,rfl⟩
    exact ⟨(⟨D,hd⟩,a),rfl⟩

theorem tangent_space_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hh : parameter_direction C P H) :
    (A,a,w) ∈ tangent_space C T P H ↔ tangent_equations C T P xs A a w := by
  rw [tangent_space_mem,tangent_equations_iff hp hk h₂ ht hc hP,
    incidence_velocity_iff hp hk h₂ he ht hc hP hh]

end BMSZ.Orbit.Eigenflag
