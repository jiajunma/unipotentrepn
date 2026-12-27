import CombUnipotent.Analysis.IntegralPolarActual
import CombUnipotent.Orbit.ExactDeterminant

/-! # Determinants on invariant subquotients of a graded centralizer -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

def Stable (g : V ≃ₗ[ℂ] V) (U : Submodule ℂ V) : Prop := ∀ x ∈ U, g x ∈ U

open scoped Classical in
def detOn (g : V ≃ₗ[ℂ] V) (U : Submodule ℂ V) : ℂ :=
  if hu : Stable g U then LinearMap.det (g.toLinearMap.restrict (p := U) (q := U) hu) else 0

variable {U A B : Submodule ℂ V} {T : Submodule ℂ W}

omit [FiniteDimensional ℂ V] in
theorem Stable.inf (ha : Stable g A) (hb : Stable g B) : Stable g (A ⊓ B) :=
  fun x hx ↦ ⟨ha x hx.1, hb x hx.2⟩

def Stable.auto (hu : Stable g U) : U ≃ₗ[ℂ] U :=
  LinearEquiv.ofInjectiveEndo (g.toLinearMap.restrict (p := U) (q := U) hu)
    fun _ _ h ↦ Subtype.ext (g.injective (congrArg Subtype.val h))

theorem Stable.det (hu : Stable g U) :
    detOn g U = LinearMap.det hu.auto.toLinearMap := by
  rw [detOn,dite_eq_left hu]
  rfl

theorem Stable.ne (hu : Stable g U) : detOn g U ≠ 0 := by
  rw [hu.det,← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem detOn_id (hu : ∀ x ∈ U, g x = x) : detOn g U = 1 := by
  have hs : Stable g U := fun x h ↦ (hu x h).symm ▸ h
  have hi : hs.auto.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext (hu x x.prop)
  rw [hs.det,hi,LinearMap.det_id]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem det_intertwine (u : Module.End ℂ V) (v : Module.End ℂ W) (i : V ≃ₗ[ℂ] W)
    (hi : ∀ x, i (u x) = v (i x)) : LinearMap.det u = LinearMap.det v := by
  have he : i.toLinearMap ∘ₗ u ∘ₗ i.symm.toLinearMap = v := by
    ext x
    change i (u (i.symm x)) = _
    rw [hi,i.apply_symm_apply]
  rw [← he,det_conj]

theorem detOn_congr (hu : Stable g U) (ht : Stable h T) (i : U ≃ₗ[ℂ] T)
    (hi : ∀ x : U, (i (hu.auto x)).val = h (i x)) : detOn g U = detOn h T := by
  rw [hu.det,ht.det]
  exact det_intertwine _ _ i fun x ↦ Subtype.ext (hi x)

theorem detOn_split (hu : Stable g U) (ha : Stable g A) (hb : Stable g B)
    (hA : A ≤ U) (hB : B ≤ U) (hz : Disjoint A B)
    (hd : ∀ x ∈ U, ∃ a ∈ A, ∃ b ∈ B, a + b = x) :
    detOn g U = detOn g A * detOn g B := by
  let i : (A × B) →ₗ[ℂ] U :=
    (Submodule.inclusion hA).coprod (Submodule.inclusion hB)
  have hi : Function.Bijective i := by
    constructor
    · apply ker_eq_bot.mp
      rw [eq_bot_iff]
      rintro ⟨a,b⟩ hx
      have he : a.val + b.val = 0 := congrArg Subtype.val (mem_ker.mp hx)
      have ha : a.val = 0 := (Submodule.disjoint_def.mp hz _ a.prop)
        (by rw [eq_neg_of_add_eq_zero_left he]; exact B.neg_mem b.prop)
      rw [ha,zero_add] at he
      exact Prod.ext (Subtype.ext ha) (Subtype.ext he)
    · rintro ⟨x,hx⟩
      obtain ⟨a,ha,b,hb,rfl⟩ := hd x hx
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩), rfl⟩
  rw [hu.det,ha.det,hb.det,← LinearMap.det_prodMap]
  symm
  apply det_intertwine _ _ (LinearEquiv.ofBijective i hi)
  intro x
  exact Subtype.ext (map_add g x.1.val x.2.val).symm

theorem detOn_exact (hu : Stable g U) (ha : Stable g A) (hle : A ≤ U)
    (π : U →ₗ[ℂ] W) (hπ : Function.Surjective π)
    (hk : ∀ x : U, π x = 0 ↔ x.val ∈ A) (v : Module.End ℂ W)
    (hv : ∀ x : U, π (hu.auto x) = v (π x)) :
    detOn g U = detOn g A * LinearMap.det v := by
  have hs : Function.Surjective v := by
    intro y
    obtain ⟨x,rfl⟩ := hπ y
    obtain ⟨z,rfl⟩ := hu.auto.surjective x
    exact ⟨π z, (hv z).symm⟩
  let w := LinearEquiv.ofInjectiveEndo v (LinearMap.injective_iff_surjective.mpr hs)
  let P := A.comap U.subtype
  let i : P ≃ₗ[ℂ] A := Submodule.comapSubtypeEquivOfLe hle
  let u : Module.End ℂ P := i.symm.toLinearMap ∘ₗ ha.auto.toLinearMap ∘ₗ i.toLinearMap
  have hk' : ker π = P := by ext x; exact (mem_ker.trans (hk x))
  have he := det_exact π hπ hk' hu.auto.toLinearMap u w.symm.toLinearMap
    (fun x ↦ rfl) (fun x ↦ by
      change w.symm (π (hu.auto x)) = _
      rw [hv]; exact w.symm_apply_apply _)
  have hd : LinearMap.det u = LinearMap.det ha.auto.toLinearMap := det_conj _ i.symm
  have hw : LinearMap.det w.symm.toLinearMap * LinearMap.det v = 1 := by
    rw [← det_comp,show w.symm.toLinearMap ∘ₗ v = LinearMap.id from
      LinearMap.ext fun x ↦ w.symm_apply_apply x,det_id]
  rw [hu.det,ha.det,← hd,← he,mul_assoc,hw,mul_one]

end BMSZ.ClassicalSpace.PolarOrbit
