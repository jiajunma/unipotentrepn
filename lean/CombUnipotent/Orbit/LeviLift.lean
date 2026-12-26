import CombUnipotent.Orbit.LeviMiddle
import CombUnipotent.Orbit.ResidualForm

/-! # Lifting a complex flag out of a Witt quotient -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {E : Submodule ℂ V}
  {R S : Submodule ℂ (middle C E)} {xs bs : DualPart} {o : Bool} {k : ℕ}

/-- Inverse image in the perpendicular, using Witt coordinates. -/
def enlarge (R : Submodule ℂ (middle C E)) : Submodule ℂ V :=
  E ⊔ R.map (middle C E).subtype

theorem le_enlarge (R : Submodule ℂ (middle C E)) : E ≤ enlarge R := le_sup_left

theorem mem_enlarge {x : V} :
    x ∈ enlarge R ↔ ∃ u : E, ∃ v : middle C E, v ∈ R ∧ x = u.val + v.val := by
  constructor
  · intro hx
    obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨⟨u,hu⟩,v,hv,rfl⟩
  · rintro ⟨u,v,hv,rfl⟩
    exact Submodule.add_mem_sup u.prop ⟨v,hv,rfl⟩

theorem enlarge_sup (R S : Submodule ℂ (middle C E)) :
    enlarge (R ⊔ S) = enlarge R ⊔ enlarge S := by
  unfold enlarge
  rw [Submodule.map_sup]
  rw [sup_assoc E _ (E ⊔ _),sup_left_comm _ E,← sup_assoc E E,sup_idem]

theorem enlarge_le (h : R ≤ S) : enlarge R ≤ enlarge S :=
  sup_le_sup_left (Submodule.map_mono h) _

variable [FiniteDimensional ℂ V] (he : Isotropic C E)
include he

theorem enlarge_dim (R : Submodule ℂ (middle C E)) :
    finrank ℂ (enlarge R) = finrank ℂ E + finrank ℂ R := he.extend_dim R

theorem enlarge_perp (R : Submodule ℂ (middle C E)) :
    C.B.orthogonal (enlarge R) = enlarge (he.adapted.space.B.orthogonal R) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,v,rfl⟩ := he.split_perp (x := x) (fun _ hy ↦ hx _ (le_enlarge R hy))
    refine mem_enlarge.mpr ⟨u,v,?_,rfl⟩
    intro y hy
    have ha := hx y.val (Submodule.mem_sup_right ⟨y,hy,rfl⟩)
    rw [map_add,C.B_swap u.val y.val,middle_le C E y.prop _ u.prop,
      mul_zero,zero_add] at ha
    exact ha
  · intro hx y hy
    obtain ⟨u,v,hv,rfl⟩ := mem_enlarge.mp hx
    obtain ⟨w,z,hz,rfl⟩ := mem_enlarge.mp hy
    have ha : C.B z.val v.val = 0 := hv z hz
    rw [map_add C.B,LinearMap.add_apply,map_add,map_add,he.null _ w.prop _ u.prop,
      middle_le C E v.prop _ w.prop,C.B_swap u.val z.val,
      middle_le C E z.prop _ u.prop,ha,mul_zero,zero_add,zero_add]

theorem enlarge_null (hr : he.adapted.space.Null R) : C.Null (enlarge R) := by
  have h : enlarge R ≤ C.B.orthogonal (enlarge R) := by
    rw [he.enlarge_perp]
    exact enlarge_le (fun _ hx _ hy ↦ hr _ hy _ hx)
  exact fun _ hx _ hy ↦ h hy _ hx

variable (ht : T ∈ C.g) (hi : ∀ x ∈ E, T x ∈ E)

theorem mid_pow_mod (i : ℕ) (x : middle C E) :
    (T^i) x - ((he.mid ht hi ^ i) x).val ∈ E := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    have ha := hi _ ih
    rw [map_sub] at ha
    simpa only [sub_add_sub_cancel] using E.add_mem ha (he.mid_mod ht hi ((he.mid ht hi ^ i) x))

theorem enlarge_invariant (hr : ∀ x ∈ R, he.mid ht hi x ∈ R) :
    ∀ x ∈ enlarge R, T x ∈ enlarge R := by
  intro x hx
  obtain ⟨u,v,hv,rfl⟩ := mem_enlarge.mp hx
  rw [map_add]
  refine mem_enlarge.mpr ⟨⟨_,E.add_mem (hi _ u.prop) (he.mid_mod ht hi v)⟩,
    _,hr _ hv,?_⟩
  dsimp
  abel

theorem enlarge_map (R : Submodule ℂ (middle C E)) (i : ℕ) :
    (enlarge R).map (T^i) ⊔ E = enlarge (R.map (he.mid ht hi ^ i)) := by
  apply le_antisymm
  · refine sup_le ?_ (le_enlarge _)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,v,hv,rfl⟩ := mem_enlarge.mp hx
    have hu : (T^i) u.val ∈ E := by
      induction i with
      | zero => exact u.prop
      | succ i ih =>
        rw [pow_succ',mul_apply_eq_comp]
        exact hi _ ih
    rw [map_add]
    refine mem_enlarge.mpr ⟨⟨_,E.add_mem hu (he.mid_pow_mod ht hi i v)⟩,
      _,⟨v,hv,rfl⟩,?_⟩
    dsimp
    abel
  · refine sup_le le_sup_right ?_
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨v.val,Submodule.mem_sup_right ⟨v,hv,rfl⟩,rfl⟩,
      _,E.neg_mem (he.mid_pow_mod ht hi i v),?_⟩
    dsimp
    abel

theorem enlarge_mod (R : Submodule ℂ (middle C E)) (i : ℕ) :
    modDim ((enlarge R).map (T^i)) E = finrank ℂ (R.map (he.mid ht hi ^ i)) := by
  have h := modDim_sup ((enlarge R).map (T^i)) E
  rw [he.enlarge_map ht hi,he.enlarge_dim] at h
  omega

theorem enlarge_residual (R : Submodule ℂ (middle C E)) (i : ℕ) :
    residualRank C T (enlarge R) i =
      residualRank he.adapted.space (he.mid ht hi) R i := by
  unfold residualRank
  rw [he.enlarge_perp]
  let U := he.adapted.space.B.orthogonal R
  have hl := modDim_sup ((enlarge U).map (T^i)) (enlarge R)
  have hr := modDim_sup (U.map (he.mid ht hi ^ i)) R
  have hx : (enlarge U).map (T^i) ⊔ enlarge R =
      enlarge (U.map (he.mid ht hi ^ i) ⊔ R) := by
    rw [enlarge_sup,← he.enlarge_map ht hi,sup_assoc,sup_eq_right.mpr (le_enlarge R)]
  rw [hx,he.enlarge_dim,he.enlarge_dim] at hl
  change modDim ((enlarge U).map (T^i)) (enlarge R) =
    modDim (U.map (he.mid ht hi ^ i)) R
  omega

end BMSZ.Orbit.Isotropic
