import CombUnipotent.Orbit.Eigenflag.CartanLevels

/-! # Cartan action on admissible flags -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

omit [FiniteDimensional ℂ V] in
theorem graded_orthogonal (C : ClassicalSpace V) {x : V} (hx : x ∈ C.B.orthogonal P) :
    C.S x ∈ C.B.orthogonal (P.map C.S) := by
  rw [BilinForm.mem_orthogonal_iff] at hx ⊢
  rintro _ ⟨y,hy,rfl⟩
  rw [C.B_S,hx _ hy,mul_zero]

omit [FiniteDimensional ℂ V] in
theorem cartan_pair (ht : T ∈ C.p) (h : PairSpace C T j P) :
    PairSpace C T j (P.map C.L) := by
  rw [cartan_image]
  constructor
  · exact fun x hx ↦ ⟨C.S x,h.lower (graded_level ht hx),C.S_sq _⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (graded_level ht (h.upper hx)).1
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := h.lift hx
    exact ⟨(-1:ℂ)^j • C.S y,(C.B.orthogonal _).smul_mem _ (graded_orthogonal C hy),
      by rw [map_smul,grade_pow ht]⟩

theorem cartan_dim (C : ClassicalSpace V) (P : Submodule ℂ V) :
    finrank ℂ (P.map C.L) = finrank ℂ P := by
  exact le_antisymm (Submodule.finrank_map_le _ _)
    ((congrArg (fun Q : Submodule ℂ V ↦ finrank ℂ Q)
      (cartan_square C P)).symm.le.trans (Submodule.finrank_map_le _ _))

/-- The Cartan operator acts on the actual admissible flags. -/
theorem cartan_flag (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (ht : T ∈ C.p) (hc : HasColumns T (induce o k xs)) (h : admissible C T xs k P) :
    admissible C T xs k (P.map C.L) := by
  have he := single_pair_iff (P := P) hp ht.1 (top_columns hp hk h₂ hc)
  obtain ⟨hP,hd⟩ := he.mp h
  exact (single_pair_iff hp ht.1 (top_columns hp hk h₂ hc)).mpr
    ⟨cartan_pair ht hP,(cartan_dim C P).trans hd⟩

end BMSZ.Orbit.Eigenflag
