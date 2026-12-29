import CombUnipotent.Orbit.Eigenflag.BracketSpecialization

/-! # The eigenflag cone specializes along every regular family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {p : Brackets V k} {L : Fin k → Dual ℂ V}
  {E : Type*} [AddCommGroup E] [Module ℂ E] {S : Set E}
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {F : E → Brackets V k}
  {Y : E → C.g} {a : E → ℂ}

/-- A regular specialization of the actual eigenflag cone,
including the vertex and all boundary middle orbits. -/
theorem flag_tensor_specialization (ht : T ∈ C.g) (hf : regular_vector e F)
    (hy : regular_vector e Y) (ha : regular_vector e a) (hs : meets_origin e S)
    (hi : ∀ y ∈ S, flag_tensor C xs k (T + (Y y).val) (a y) (F y)) :
    flag_tensor C xs k (T + (Y 0).val) (a 0) (F 0) := by
  by_cases hz : F 0 = 0
  · exact Or.inl hz
  obtain ⟨L,h₀⟩ := bracket_nonzero hz
  let D := {y | y ∈ S ∧ F y L ≠ 0}
  have hd : meets_origin e D :=
    hs.restrict ((hf.bracket L).nonzero h₀) (fun _ h h' ↦ ⟨h,h'⟩)
  have hc (y) (h : y ∈ D) := (hi y h.1).chart h.2
  exact flag_tensor.of_chart
    (specialize_bracket_plane ht hf hy ha h₀ hd (fun y h ↦ (hc y h).1))
    (specialize_plucker hf h₀ hd (fun y h ↦ (hc y h).2))

/-- Removing the cone vertex leaves exactly the actual
eigenflag projection, with the middle rank inequalities. -/
theorem flag_tensor_exists (C : ClassicalSpace V) (xs : DualPart)
    (k : ℕ) (Y : Module.End ℂ V) (a : ℂ) :
    (∃ p, flag_tensor C xs k Y a p ∧ p ≠ 0) ↔ ∃ P, incidence C xs k Y a P := by
  constructor
  · rintro ⟨p,h,hp⟩
    obtain ⟨P,hi,_⟩ := h.resolve_left hp
    exact ⟨P,hi⟩
  · rintro ⟨P,hi⟩
    obtain ⟨p,hl,hp⟩ := plane_line_exists hi.2.2.1
    exact ⟨p,Or.inr ⟨P,hi,hl⟩,hp⟩

end BMSZ.Orbit.Eigenflag
