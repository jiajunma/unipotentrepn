import CombUnipotent.Orbit.Eigenflag.GraphMiddle

/-! # The affine chart of the eigenflag rank incidence -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

/-- The incidence with the middle orbit closure expressed by
the ranks of powers. The parameter may be zero. -/
def incidence (C : ClassicalSpace V) (xs : DualPart) (k : ℕ) (Y : Module.End ℂ V)
    (a : ℂ) (Q : Submodule ℂ V) : Prop :=
  Y ∈ C.g ∧ C.Null Q ∧ finrank ℂ Q = k ∧ (∀ u ∈ Q, Y u = a • u) ∧
    ∀ i, residualRank C Y Q i ≤ ranks xs i

omit [FiniteDimensional ℂ V] in
theorem incidence_zero (ht : T ∈ C.g) :
    incidence C xs k T 0 P ↔ admissible C T xs k P := by
  unfold incidence admissible
  have e : (∀ u ∈ P, T u = (0:ℂ) • u) ↔ P ≤ ker T := by
    simp only [zero_smul]
    exact ⟨fun h _ hu ↦ mem_ker.mpr (h _ hu),fun h _ hu ↦ mem_ker.mp (h hu)⟩
  rw [e,and_iff_right ht]

/-- Center the affine matrix coordinate at T and use w as the
graph coordinate relative to P. -/
def chart_points (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    (h : quotient_section P r) : Set (C.g × ℂ × (P →ₗ[ℂ] V ⧸ P)) :=
  {z | incidence C xs k (T + z.1.val) z.2.1 (graph_plane h z.2.2)}

omit [FiniteDimensional ℂ V] in
theorem chart_origin (h : quotient_section P r) (ht : T ∈ C.g) :
    0 ∈ chart_points C T xs k h ↔ admissible C T xs k P := by
  change incidence C xs k (T+0) 0 (graph_plane h 0) ↔ _
  rw [add_zero,graph_zero,incidence_zero ht]

theorem graph_incidence (h : quotient_section P r) (ht : T ∈ C.g)
    (hd : finrank ℂ P = k) (A : C.g) (a : ℂ) (w : P →ₗ[ℂ] V ⧸ P) :
    (A,a,w) ∈ chart_points C T xs k h ↔
      (∀ x ∈ P, ∀ y ∈ P, C.B ((1 + graph_lift h w) x) ((1 + graph_lift h w) y) = 0) ∧
      (∀ x ∈ P, (T+A.val) ((1 + graph_lift h w) x) = a • (1 + graph_lift h w) x) ∧
      ∀ i, finrank ℂ (range (graph_middle C h w (T+A.val) i)) ≤ ranks xs i := by
  simp only [graph_middle_rank]
  change incidence C xs k (T+A.val) a (graph_plane h w) ↔ _
  constructor
  · rintro ⟨_,hn,_,he,hm⟩
    exact ⟨fun x hx y hy ↦ hn _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩,
      fun x hx ↦ he _ ⟨x,hx,rfl⟩,hm⟩
  · rintro ⟨hn,he,hm⟩
    refine ⟨C.g.add_mem ht A.prop,?_,(graph_dimension h w).trans hd,?_,hm⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact hn x hx y hy
    · rintro _ ⟨x,hx,rfl⟩
      exact he x hx

end BMSZ.Orbit.Eigenflag
