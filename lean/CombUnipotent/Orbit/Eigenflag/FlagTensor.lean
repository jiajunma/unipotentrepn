import CombUnipotent.Orbit.Eigenflag.FrameTransport

/-! # The full cone of the eigenflag incidence and its principal charts -/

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

/-- The cone includes the zero tensor over every base point.
Only nonzero tensors encode flags. -/
def flag_tensor (C : ClassicalSpace V) (xs : DualPart) (k : ℕ)
    (Y : Module.End ℂ V) (a : ℂ) (p : Brackets V k) : Prop :=
  p = 0 ∨ ∃ P, incidence C xs k Y a P ∧ plane_line P p

omit [FiniteDimensional ℂ V] in
theorem flag_tensor.scale {a : ℂ} (h : flag_tensor C xs k T a p) (c : ℂ) :
    flag_tensor C xs k T a (c • p) := by
  rcases h with rfl | ⟨P,hi,hp⟩
  · exact Or.inl (smul_zero _)
  · exact Or.inr ⟨P,hi,hp.smul c⟩

theorem flag_tensor.chart {a : ℂ} (h : flag_tensor C xs k T a p) (hp : p L ≠ 0) :
    incidence C xs k T a (bracket_plane L p) ∧ p = p L • plucker (normalized_columns L p) := by
  rcases h with rfl | ⟨P,hi,hl⟩
  · exact (hp rfl).elim
  · exact ⟨(hl.recover hp).symm ▸ hi,plucker_reconstruction hl hp⟩

theorem flag_tensor.of_chart {a : ℂ} (hi : incidence C xs k T a (bracket_plane L p))
    (he : p = p L • plucker (normalized_columns L p)) : flag_tensor C xs k T a p :=
  Or.inr ⟨_,hi,hi.2.2.1,_,_,fun i ↦ Submodule.subset_span (Set.mem_range_self i),he⟩

end BMSZ.Orbit.Eigenflag
