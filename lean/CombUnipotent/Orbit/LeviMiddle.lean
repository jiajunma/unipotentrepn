import CombUnipotent.Orbit.LeviInduction
import CombUnipotent.Orbit.WittCoordinates

/-! # Realizing the middle block on the orthogonal Witt summand -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V} {xs bs : DualPart}

theorem middle_disjoint (hp : Isotropic C P) : Disjoint P (middle C P) :=
  hp.plane.compl.disjoint.mono_left le_sup_left

theorem perp_eq (hp : Isotropic C P) : C.B.orthogonal P = P ⊔ middle C P := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq
    (sup_le (fun _ hy _ hx ↦ hp.null _ hx _ hy) (middle_le C P)) ?_
  rw [Hermitian.dim_sup hp.middle_disjoint]
  have := C.dim_perp P
  have := hp.dimension
  omega

theorem split_perp (hp : Isotropic C P) {x : V} (hx : x ∈ C.B.orthogonal P) :
    ∃ u : P, ∃ y : middle C P, x = u.val + y.val := by
  rw [hp.perp_eq] at hx
  obtain ⟨u,hu,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  exact ⟨⟨u,hu⟩,⟨y,hy⟩,rfl⟩

def middleEquiv (hp : Isotropic C P) :
    middle C P ≃ₗ[ℂ] Middle P (C.B.orthogonal P) := by
  let Q := C.B.orthogonal P
  let F := (P.submoduleOf Q).mkQ ∘ₗ Submodule.inclusion (middle_le C P)
  refine LinearEquiv.ofBijective F ⟨ker_eq_bot.mp ?_,?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    have hh : x.val ∈ P := (Submodule.Quotient.mk_eq_zero (P.submoduleOf Q)).mp (mem_ker.mp hx)
    rw [Submodule.mem_bot]
    exact Subtype.ext (Submodule.disjoint_def.mp hp.middle_disjoint x.val hh x.prop)
  · intro y
    obtain ⟨x,rfl⟩ := (P.submoduleOf Q).mkQ_surjective y
    obtain ⟨u,v,hx⟩ := hp.split_perp x.prop
    refine ⟨v,(Submodule.Quotient.eq _).mpr ?_⟩
    change v.val - x.val ∈ P
    rw [hx,show v.val - (u.val+v.val) = -u.val by abel]
    exact P.neg_mem u.prop

/-- Put the induced endomorphism on the nondegenerate middle space. -/
def mid (hp : Isotropic C P) (ht : T ∈ C.g) (hi : ∀ x ∈ P, T x ∈ P) :
    Module.End ℂ (middle C P) :=
  hp.middleEquiv.symm.conj (quotientEnd hi (stable_perp ht hi))

theorem mid_mod (hp : Isotropic C P) (ht : T ∈ C.g) (hi : ∀ x ∈ P, T x ∈ P)
    (x : middle C P) : T x - (hp.mid ht hi x).val ∈ P := by
  have he : quotientEnd hi (stable_perp ht hi) (hp.middleEquiv x) =
      hp.middleEquiv (hp.mid ht hi x) := by
    change _ = hp.middleEquiv (hp.middleEquiv.symm _)
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have he' := (Submodule.Quotient.eq (P.submoduleOf (C.B.orthogonal P))
    (x := (T.restrict (stable_perp ht hi)) (Submodule.inclusion (middle_le C P) x))
    (y := Submodule.inclusion (middle_le C P) (hp.mid ht hi x))).mp he
  exact he'

theorem mid_skew (hp : Isotropic C P) (ht : T ∈ C.g) (hi : ∀ x ∈ P, T x ∈ P) :
    hp.mid ht hi ∈ hp.adapted.space.g := by
  intro x y
  have hl := middle_le C P y.prop _ (hp.mid_mod ht hi x)
  have hr : C.B x (T y - (hp.mid ht hi y).val) = 0 := by
    rw [C.B_swap,middle_le C P x.prop _ (hp.mid_mod ht hi y),mul_zero]
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at hl
  rw [map_sub,sub_eq_zero] at hr
  have := ht x y
  rw [hl,hr] at this
  exact this

theorem mid_columns (hp : Isotropic C P) (ht : T ∈ C.g) (h : Flag C T xs bs P) :
    HasColumns (hp.mid ht h.invariant) xs :=
  ((blocks_iff ht).mp h).2.choose_spec.2.conj hp.middleEquiv.symm

end BMSZ.Orbit.Isotropic
