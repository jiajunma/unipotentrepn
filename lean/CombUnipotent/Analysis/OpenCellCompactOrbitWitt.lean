import CombUnipotent.Analysis.OpenCellCompactOrbitTransverse

/-! # A reduction of the open-orbit test to Witt extension on the second space -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing Kernel
variable {G H S X J : Type*} [Group G] [Group H] [Group S] [Group X] [Group J]
  {m : G →* H} {η : S →* H} {j : X →* H} {a : G →* J} {b : H →* J}
  {Z D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {A : G →* (U →L[ℝ] U)} {B : H →* (D →L[ℝ] D)}
  {Q : Gram.Parabolic m η j} {Y : Gram.Witt Q A B Z}
  {T : J →* ((U × D) →L[ℝ] (U × D))} {P : Subgroup J}
  {L : Type*} [Group L] {i₁ : L →* G} {j₁ : L →* X}
namespace Diagonal
variable {I : Type*}

/-- Use the real parts of the defining forms. The extra operators can
include multiplication by the imaginary unit and the real structure. -/
structure Forms (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D)))
    (I : Type*) where
  u : U → U → ℝ
  d : D → D → ℝ
  nondeg : ∀ x, (∀ y, u x y = 0) → x = 0
  zero : ∀ y, d 0 y = 0
  split : ∀ x y z w, d (Y.j x + Y.l z) (Y.j y + Y.l w) = u x y
  preserve : ∀ t x y,
    d (T t x).2 (T t y).2 - u (T t x).1 (T t y).1 = d x.2 y.2 - u x.1 y.1
  a : I → U →ₗ[ℝ] U
  b : I → D →ₗ[ℝ] D
  c : I → Z →ₗ[ℝ] Z
  commute : ∀ i t x, T t (a i x.1,b i x.2) = (a i (T t x).1,b i (T t x).2)
  middle : ∀ i x, b i (Y.j x) = Y.j (a i x)
  iso : ∀ i z, b i (Y.l z) = Y.l (c i z)

namespace Forms
variable (W : Forms Y T I)

/-- Witt extension only for the two embeddings of the split plane.
For covers this includes surjectivity onto the classical matrix group. -/
def Extends : Prop :=
  ∀ e f : U × Z →ₗ[ℝ] D, Function.Injective e → Function.Injective f →
    (∀ i x, e (W.a i x.1,W.c i x.2) = W.b i (e x)) →
    (∀ i x, f (W.a i x.1,W.c i x.2) = W.b i (f x)) →
    (∀ x y, W.d (e x) (e y) = W.u x.1 y.1) →
    (∀ x y, W.d (f x) (f y) = W.u x.1 y.1) →
    ∃ h, ∀ x, B h (e x) = f x

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
def source (Y : Gram.Witt Q A B Z) (T : J →* ((U × D) →L[ℝ] (U × D))) (t : J) :
    U × Z →ₗ[ℝ] D :=
  Y.j.toLinearMap.comp (first Y T t) + Y.l.toLinearMap.comp (LinearMap.snd ℝ U Z)

include W
omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem isotropic (t : J) (x y) :
    W.d (second Y T t x) (second Y T t y) = W.u (first Y T t x) (first Y T t y) :=
  sub_eq_zero.mp ((W.preserve t (planeMap Y x) (planeMap Y y)).trans
    (sub_eq_zero.mpr (W.split _ _ _ _)))

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] [FiniteDimensional ℝ U] in
theorem intertwine (t : J) (i : I) (x : U × Z) :
    first Y T t (W.a i x.1,W.c i x.2) = W.a i (first Y T t x) ∧
    second Y T t (W.a i x.1,W.c i x.2) = W.b i (second Y T t x) := by
  have e := W.commute i t (planeMap Y x)
  change T t (W.a i x.1,W.b i (Y.j x.1 + Y.l x.2)) = _ at e
  rw [map_add,W.middle,W.iso] at e
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

omit [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] in
theorem target_injective {t : J} (h : minor Y T t ≠ 0) :
    Function.Injective (second Y T t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : first Y T t x = 0 := by
    apply W.nondeg
    intro u
    obtain ⟨y,rfl⟩ := first_onto h u
    rw [← W.isotropic,hx,W.zero]
  have hm : T t (planeMap Y x) = 0 := Prod.ext he hx
  have h₀ : planeMap Y x = 0 := by
    have e := congrArg (T t⁻¹) hm
    rw [map_zero] at e
    change (T t⁻¹*T t) (planeMap Y x) = 0 at e
    rw [← map_mul,inv_mul_cancel,map_one] at e
    exact e
  change plane Y x.1 x.2 = 0 at h₀
  have hu : x.1 = 0 := congrArg Prod.fst h₀
  have hz : Y.j x.1 + Y.l x.2 = 0 := congrArg Prod.snd h₀
  rw [hu,map_zero,zero_add] at hz
  exact Prod.ext hu (Y.l.injective (hz.trans (map_zero Y.l).symm))

omit W [FiniteDimensional ℝ Z] in
theorem source_injective {t : J} (h : minor Y T t ≠ 0) :
    Function.Injective (source Y T t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change Y.j (first Y T t x) + Y.l x.2 = 0 at hx
  have he := congrArg (ContinuousLinearMap.adjoint Y.j.toContinuousLinearMap) hx
  rw [map_add,Gram.left_inverse,Gram.adjoint_zero _ (Y.orth _),add_zero,map_zero] at he
  rw [he,map_zero,zero_add] at hx
  have hz : x.2 = 0 := Y.l.injective (hx.trans (map_zero Y.l).symm)
  refine Prod.ext (first_injective h ?_) hz
  rw [show (x.1,(0 : Z)) = x from Prod.ext rfl hz.symm]
  exact he.trans (map_zero (first Y T t)).symm

omit W [FiniteDimensional ℝ Z] [FiniteDimensional ℝ D] in
theorem normalize {t : J} (h : minor Y T t ≠ 0) :
    ∃ r : (U × Z) ≃ₗ[ℝ] (U × Z), ∀ x, r x = (first Y T t x,x.2) := by
  let r := (first Y T t).prod (LinearMap.snd ℝ U Z)
  let a := LinearMap.equivOfDetNeZero ((first Y T t).comp (LinearMap.inl ℝ U Z)) h
  have hi : Function.Injective r := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,z⟩ he
    have hz : z = 0 := congrArg Prod.snd he
    subst z
    have hu : first Y T t (u,0) = 0 := congrArg Prod.fst he
    exact Prod.ext (a.injective (hu.trans (map_zero a).symm)) rfl
  have hs : Function.Surjective r := by
    rintro ⟨u,z⟩
    obtain ⟨w,hw⟩ := a.surjective (u - first Y T t (0,z))
    refine ⟨(w,z),Prod.ext ?_ rfl⟩
    change first Y T t (w,z) = u
    change first Y T t (w,0) = _ at hw
    rw [show (w,z) = (w,(0 : Z)) + ((0 : U),z) by simp, map_add,hw,sub_add_cancel]
  exact ⟨LinearEquiv.ofBijective r ⟨hi,hs⟩,fun _ ↦ rfl⟩

omit [FiniteDimensional ℝ Z] in
theorem align (he : W.Extends) {t : J} (h : minor Y T t ≠ 0) :
    ∃ k, ∀ x, B k (source Y T t x) = second Y T t x := by
  obtain ⟨r,hr⟩ := normalize h
  have hc (i : I) (x : U × Z) :
      r.symm (W.a i x.1,W.c i x.2) = (W.a i (r.symm x).1,W.c i (r.symm x).2) := by
    obtain ⟨y,rfl⟩ := r.surjective x
    rw [r.symm_apply_apply,hr]
    apply r.injective
    rw [r.apply_symm_apply,hr,(W.intertwine t i y).1]
  have hp (x : U × Z) : first Y T t (r.symm x) = x.1 := by
    have ha := r.apply_symm_apply x
    rw [hr] at ha
    exact congrArg Prod.fst ha
  have hi (i : I) (x : U × Z) :
      source Y T t (W.a i x.1,W.c i x.2) = W.b i (source Y T t x) := by
    change Y.j (first Y T t _) + Y.l (W.c i x.2) = W.b i (Y.j (first Y T t x)+Y.l x.2)
    rw [(W.intertwine t i x).1,map_add,W.middle,W.iso]
  let e := (source Y T t).comp r.symm.toLinearMap
  let f := (second Y T t).comp r.symm.toLinearMap
  suffices ∃ k, ∀ x, B k (e x) = f x by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,fun x ↦ by simpa [e,f] using hk (r x)⟩
  apply he e f ((source_injective h).comp r.symm.injective)
    ((W.target_injective h).comp r.symm.injective)
  · intro i x
    simpa only [e,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hc] using hi i (r.symm x)
  · intro i x
    simpa only [f,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,hc] using
      (W.intertwine t i (r.symm x)).2
  · intro x y
    exact (W.split (first Y T t (r.symm x)) (first Y T t (r.symm y))
      (r.symm x).2 (r.symm y).2).trans (by rw [hp,hp])
  · intro x y
    exact (W.isotropic t (r.symm x) (r.symm y)).trans (by rw [hp,hp])

end Forms

omit [FiniteDimensional ℝ Z] in
theorem transverse (R : Diagonal Y P T a b) (W : Forms Y T I)
    (he : W.Extends) {t : J} (h : minor Y T t ≠ 0) :
    ∃ k, (b k)⁻¹ * t ∈ P := by
  obtain ⟨k,hk⟩ := W.align he h
  refine ⟨k,(R.flag _).mpr ?_⟩
  intro u z
  refine ⟨first Y T t (u,z),z,?_⟩
  have h₁ : T t (plane Y u z) = (first Y T t (u,z),second Y T t (u,z)) := rfl
  rw [← map_inv,map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply,h₁,R.right,← hk]
  have e : B k⁻¹ (B k (Forms.source Y T t (u,z))) = Forms.source Y T t (u,z) := by
    change (B k⁻¹ * B k) _ = _
    rw [← map_mul,inv_mul_cancel,map_one]; rfl
  rw [e]; rfl

end Diagonal

end Compact
end BMSZ.Analysis.OpenCell
