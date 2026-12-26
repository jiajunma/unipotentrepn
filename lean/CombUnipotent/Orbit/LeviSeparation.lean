import CombUnipotent.Orbit.LeviColumns

/-! # Separating the two power filtrations on the orthogonal complement -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace
open HalfFlag (ker_up slice)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {d : ℕ → ℕ} {i j r : ℕ}
  {P : Submodule ℂ V} {xs bs : DualPart}

theorem dual_slice (ht : T ∈ C.g) (i r : ℕ) :
    C.B.orthogonal (ker (T^i) ⊓ range (T^r)) = ker (T^r) ⊔ range (T^i) := by
  have h : C.B.orthogonal (range (T^i)) = ker (T^i) := by
    rw [← orthogonal_ker_pow ht,BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]
  have hg : ker (T^i) ⊓ range (T^r) = C.B.orthogonal (ker (T^r) ⊔ range (T^i)) := by
    rw [orthogonal_sup,h,orthogonal_ker_pow ht,inf_comm]
  rw [hg,BilinForm.orthogonal_orthogonal C.nondegenerate (reflexive C)]

theorem perp_bound (ht : T ∈ C.g) (d : ℕ → ℕ) (i : ℕ) :
    C.B.orthogonal (space T d) ≤ ker (T^(i+d i)) ⊔ range (T^i) := by
  rw [← dual_slice ht]
  exact BilinForm.orthogonal_le (layer_le T d i)

theorem perp_image (ht : T ∈ C.g) (hd : d i ≤ j) :
    (C.B.orthogonal (space T d)).map (T^j) ≤ ker (T^i) ⊔ range (T^(i+j)) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (perp_bound ht d i hx)
  rw [map_add]
  refine Submodule.add_mem_sup ?_ ⟨z,?_⟩
  · have hk := ker_up T (Nat.add_le_add_left hd i) hy
    rwa [pow_add,Module.End.mul_eq_comp,mem_ker,comp_apply] at hk
  · rw [Nat.add_comm,pow_add,Module.End.mul_eq_comp,comp_apply]

/-- If the adjacent column heights agree, there is no string
ending at the intervening length. This is the only boundary case. -/
theorem no_string (h : column T (i+r) = column T (i+r+1)) :
    ker (T^(i+1)) ⊓ range (T^r) ≤ ker (T^i) ⊔ range (T^(r+1)) := by
  let A := ker (T^i) ⊓ range (T^r)
  let B := ker (T^(i+1)) ⊓ range (T^(r+1))
  have hk := ker_up T (Nat.le_succ i : i ≤ i+1)
  have hr := image_pow_le T (Nat.le_succ r : r ≤ r+1)
  have hi : A ⊓ B = ker (T^i) ⊓ range (T^(r+1)) :=
    le_antisymm (inf_le_inf inf_le_left inf_le_right)
      (le_inf (inf_le_inf_left _ hr) (inf_le_inf_right _ hk))
  have he : A ⊔ B = ker (T^(i+1)) ⊓ range (T^r) := by
    apply Submodule.eq_of_le_of_finrank_eq
      (sup_le (inf_le_inf_right _ hk) (inf_le_inf_left _ hr))
    have ha := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hi] at ha
    have h₀ := slice T i r
    have h₁ := slice T (i+1) r
    have h₂ := slice T i (r+1)
    have h₃ := slice T (i+1) (r+1)
    rw [show i+1+r = i+r+1 by omega] at h₁
    rw [← Nat.add_assoc] at h₂
    rw [show i+1+(r+1) = i+r+1+1 by omega] at h₃
    have := rank_step T (i+r)
    have := rank_step T (i+r+1)
    unfold A B at *
    simp only [Nat.succ_eq_add_one] at *
    omega
  rw [← he]
  exact sup_le (le_sup_of_le_left inf_le_left) (le_sup_of_le_right inf_le_right)

theorem paired_bound (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (hj : cut xs bs (i+1) ≤ j) :
    (C.B.orthogonal (space T (cut xs bs))).map (T^j) ≤
      ker (T^i) ⊔ range (T^(i+1+cut xs bs (i+1))) := by
  have hl := perp_image ht ((cut_mono hs hb i.le_succ).trans hj)
  rcases hj.lt_or_eq with hm|rfl
  · exact hl.trans (sup_le_sup_left (image_pow_le T (by omega)) _)
  have hr := perp_image ht (show cut xs bs (i+1) ≤ cut xs bs (i+1) from le_rfl)
  have he : column T (i+(i+cut xs bs (i+1))) = column T (i+(i+cut xs bs (i+1))+1) := by
    rw [show i+(i+cut xs bs (i+1)) = 2*i+cut xs bs (i+1) by omega,← hc.height,← hc.height,
      pair_first hs hb,pair_height hs hb i le_rfl]
  rw [show i+1+cut xs bs (i+1) = i+cut xs bs (i+1)+1 by omega] at hr ⊢
  intro x hx
  obtain ⟨y,hy,z,hz,hx'⟩ := Submodule.mem_sup.mp (hr hx)
  have hy' : y ∈ ker (T^i) ⊔ range (T^(i+cut xs bs (i+1))) :=
    (Submodule.add_mem_iff_left _ (Submodule.mem_sup_right (image_pow_le T (Nat.le_succ _) hz))).mp
      (hx'.symm ▸ hl hx)
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy'
  have hv' := (Submodule.add_mem_iff_right _ (ker_up T i.le_succ hu)).mp hy
  rw [← hx']
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left hu)
    (no_string he ⟨hv',hv⟩)) (Submodule.mem_sup_right hz)

end BMSZ.Orbit.Levi
