import CombUnipotent.Orbit.LeviSeparation

/-! # Sharp image bounds at a cut separating the columns -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace
open HalfFlag (ker_up)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {d : ℕ → ℕ} {i j r : ℕ}
  {P U : Submodule ℂ V} {xs bs : DualPart}

theorem mem_of_levels (hd : Monotone d) {x : V} (hx : x ∈ ker (T^i))
    (hl : ∀ k < i, x ∈ ker (T^k) ⊔ range (T^(k+1+d (k+1)))) : x ∈ space T d := by
  induction i generalizing x with
  | zero =>
    have he : x = 0 := by simpa using mem_ker.mp hx
    rw [he]; exact Submodule.zero_mem _
  | succ i ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (hl i i.lt_succ_self)
    have hk := (Submodule.add_mem_iff_right _ (ker_up T i.le_succ hy)).mp hx
    refine Submodule.add_mem _ (ih hy ?_) (layer_le T d (i+1) ⟨hk,hz⟩)
    intro k hk
    have he : z ∈ range (T^(k+1+d (k+1))) :=
      image_pow_le T (Nat.add_le_add (by omega) (hd (by omega))) hz
    exact (Submodule.add_mem_iff_left _ (Submodule.mem_sup_right he)).mp (hl k (by omega))

theorem modDim_exact [FiniteDimensional ℂ V] {f : V →ₗ[ℂ] W}
    (hl : ker f ⊓ U ≤ P) (hr : P ≤ (ker f ⊓ P) ⊔ U) :
    modDim U P + finrank ℂ (P.map f) = finrank ℂ (U.map f) := by
  have h₁ := Parabolic.dim_image U f
  have h₂ := Parabolic.dim_image (U ⊓ P) f
  have hi : ker f ⊓ (U ⊓ P) = ker f ⊓ U := by rw [← inf_assoc,inf_eq_left.mpr hl]
  have hm : (U ⊓ P).map f = P.map f := by
    refine le_antisymm (Submodule.map_mono inf_le_right) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp (hr hx)
    refine ⟨z,⟨hz,(Submodule.add_mem_iff_right _ hy.2).mp hx⟩,?_⟩
    rw [map_add,mem_ker.mp hy.1,zero_add]
  rw [hi,hm] at h₂
  have := modDim_inf U P
  omega

variable [FiniteDimensional ℂ V]

theorem level_lower (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (hl : cut xs bs i ≤ j) :
    ker (T^i) ⊓ (C.B.orthogonal (space T (cut xs bs))).map (T^j) ≤ space T (cut xs bs) := by
  intro x hx
  exact mem_of_levels (cut_mono hs hb) hx.1 fun k hk ↦
    paired_bound ht hc hs hb ((cut_mono hs hb hk).trans hl) hx.2

theorem level_upper (ht : T ∈ C.g) (hd : Monotone d) (hr : j ≤ d (i+1)) :
    space T d ≤ (ker (T^i) ⊓ space T d) ⊔ (C.B.orthogonal (space T d)).map (T^j) := by
  refine space_le fun k ↦ ?_
  rcases le_or_gt k i with h|h
  · exact le_sup_of_le_left (le_inf (inf_le_left.trans (ker_up T h)) (layer_le T d k))
  apply le_sup_of_le_right
  intro x hx
  have hj := hr.trans (hd h)
  have hi : x ∈ range (T^(j+k)) := image_pow_le T (by omega) hx.2
  rw [pow_add,Module.End.mul_eq_comp,range_comp] at hi
  obtain ⟨y,hy,rfl⟩ := hi
  refine ⟨y,?_,rfl⟩
  have hk : y ∈ ker (T^(k+j)) := by
    rw [pow_add,Module.End.mul_eq_comp,mem_ker,comp_apply]
    exact mem_ker.mp hx.1
  have hp := BilinForm.orthogonal_le (B := C.B) (separate T hd k)
  rw [orthogonal_sup,orthogonal_ker_pow ht,
    ← orthogonal_ker_pow ht (k+1+d (k+1)),BilinForm.orthogonal_orthogonal C.nondegenerate
    (reflexive C)] at hp
  have : d k ≤ d (k+1) := hd k.le_succ
  exact hp ⟨hy,ker_up T (by omega) hk⟩

end BMSZ.Orbit.Levi
