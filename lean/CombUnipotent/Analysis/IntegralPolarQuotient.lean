import CombUnipotent.Analysis.IntegralPolarSplit

/-! # Complete reducibility descends to arbitrary quotients on a subgroup -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

universe u
variable {E : Type u} {V G F T : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup T] [Module ℂ T] {Q : ClassicalSpace V} {s : Cover G Q}
  {f : G → E} {h : G → F}

variable {L : Type*} [Group L] {i : L →* G} {D : G →* Module.End ℂ E}
  {U : Submodule ℂ E} {p : Module.End ℂ E}

variable {σ : L →* Module.End ℂ F}

theorem Projectable.reductive [FiniteDimensional ℂ V]
    (h : Projectable.{u} s i) (hD : Algebraic s D)
    (A : E →ₗ[ℂ] F) (ha : Function.Surjective A)
    (he : ∀ l x, A (D (i l) x) = σ l (A x)) : Reductive σ where
  finite x := by
    obtain ⟨y,rfl⟩ := ha x
    obtain ⟨B,hb,hi,hy⟩ := hD.finite y
    refine ⟨B.map A,hb.map A,?_,⟨y,hy,rfl⟩⟩
    rintro l _ ⟨v,hv,rfl⟩
    exact ⟨_,hi (i l) v hv,he l _⟩
  split T U ht hT hu hU := by
    obtain ⟨B,hb,hi,hb'⟩ := hD.contains A ha ht
    have : FiniteDimensional ℂ B := Module.Finite.of_fg hb
    let a := A.comp B.subtype
    let r := restrict D hi
    have hr (l) (v : B) : a (r (i l) v) = σ l (a v) := he l v.val
    have hinv : Invariant (r.comp i) (U.comap a) := by
      intro l v hv
      change a (r (i l) v) ∈ U
      rw [hr]
      exact hU l _ hv
    obtain ⟨p,hp,hc⟩ := h.split (hD.restrict hi) hinv
    refine ⟨p.ker.map a ⊓ T,?_,?_,?_⟩
    · rintro l _ ⟨⟨v,hv,rfl⟩,hw⟩
      refine ⟨⟨r (i l) v,?_,hr l v⟩,hT l _ hw⟩
      change p (restrict D hi (i l) v) = 0
      rw [hc,LinearMap.mem_ker.mp hv,map_zero]
    · apply eq_bot_iff.mpr
      rintro _ ⟨hv,⟨v,hv',rfl⟩,_⟩
      have hz : v = 0 := (hp.2 _ hv).symm.trans (LinearMap.mem_ker.mp hv')
      rw [hz,map_zero]
      exact Submodule.zero_mem _
    refine le_antisymm (sup_le hu inf_le_right) ?_
    intro z hz
    obtain ⟨v,hv,rfl⟩ := hb' hz
    let w : B := ⟨v,hv⟩
    have hw : a (p w) ∈ U := hp.1 w
    refine Submodule.mem_sup.mpr ⟨_,hw,a (w-p w),⟨⟨_,?_,rfl⟩,?_⟩,?_⟩
    · change p (w-p w) = 0
      rw [map_sub,hp.2 _ (hp.1 w),sub_self]
    · rw [map_sub]; exact T.sub_mem hz (hu hw)
    rw [map_sub,add_sub_cancel]
    rfl

theorem Algebraic.reductive [FiniteDimensional ℂ V] (hD : Algebraic s D) : Reductive D :=
  Projectable.reductive (projectable s) hD LinearMap.id Function.surjective_id (fun _ _ ↦ rfl)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
