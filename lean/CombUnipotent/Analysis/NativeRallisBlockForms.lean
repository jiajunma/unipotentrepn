import CombUnipotent.Analysis.NativeRallisBlockCoordinates

/-! # The two forms and the block action in matrix coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open scoped InnerProductSpace
open Symplectic.Two
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace BlockRow
variable (F : BlockRow A U R s)
  (D₀ : Diagonal Y P T F.j F.ι)

/-- Entrywise coordinate identities for the two forms, two positive metrics
and the shared auxiliary operators on the two summands. -/
structure SplitCoordinates : Prop where
  decomposition : ∀ x, C₀.e x =
    (C.e (F.d.space.e x).1,C'.e (F.d.space.e x).2)
  source : ∀ x y, W.u (C.e x) (C.e y) = (A.space.B x (A.space.J y)).re
  target : ∀ x y, W.d (C'.e x) (C'.e y) = (U.space.B x (U.space.J y)).re
  metric₁ : ∀ x y, ⟪C.e x,C.e y⟫_ℝ = (A.space.h x y).re
  metric₂ : ∀ x y, ⟪C'.e x,C'.e y⟫_ℝ = (U.space.h x y).re
  imag : ∃ n, (∀ x, W.a n (C.e x) = C.e (Complex.I • x)) ∧
    ∀ x, W.b n (C'.e x) = C'.e (Complex.I • x)
  real : ∃ n, (∀ x, W.a n (C.e x) = C.e (A.space.J x)) ∧
    ∀ x, W.b n (C'.e x) = C'.e (U.space.J x)

namespace SplitCoordinates

variable {C C' C₀ W F} (a : F.SplitCoordinates C C' C₀ W)

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem forms :
    C₀.Forms (fun x y ↦ W.d x.2 y.2 - W.u x.1 y.1) W.extra := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [a.decomposition,a.decomposition,a.target,a.source,F.d.space.form,F.d.space.real]
    simp [ClassicalSpace.opposite]
    ring
  · obtain ⟨j,h₁,h₂⟩ := a.imag
    refine ⟨j,fun x ↦ ?_⟩
    rw [a.decomposition,a.decomposition,map_smul]
    exact Prod.ext (h₁ _) (h₂ _)
  · obtain ⟨j,h₁,h₂⟩ := a.real
    refine ⟨j,fun x ↦ ?_⟩
    rw [a.decomposition,a.decomposition,F.d.space.real]
    exact Prod.ext (h₁ _) (h₂ _)

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem metric : C₀.Metric (fun x y ↦ euclidean D D' x y) := by
  intro x y
  rw [a.decomposition,a.decomposition]
  change ⟪C.e _,C.e _⟫_ℝ + ⟪C'.e _,C'.e _⟫_ℝ = _
  rw [a.metric₁,a.metric₂,ClassicalSpace.h,ClassicalSpace.h,ClassicalSpace.h,
    F.d.space.form,F.d.space.quarter,F.d.space.real]
  simp [ClassicalSpace.opposite]

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem right : C'.Forms W.d W.b := by
  obtain ⟨i,_,hi⟩ := a.imag
  obtain ⟨j,_,hj⟩ := a.real
  exact ⟨a.target,⟨i,hi⟩,j,hj⟩

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem lower (t : R.G) (ht : ∀ u, T t (u,0) = (u,0)) (v : D') :
    (T t (0,v)).1 = 0 := by
  apply W.nondeg
  intro u
  have h := W.preserve t (0,v) (u,0)
  have hd (x : D') : W.d x 0 = 0 := by
    obtain ⟨x,rfl⟩ := C'.e.surjective x
    simpa using a.target x 0
  have hu : W.u 0 u = 0 := by
    obtain ⟨u,rfl⟩ := C.e.surjective u
    simpa using a.source 0 u
  rw [ht] at h
  simpa [hd,hu] using h

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem lift_fixed (t : R.G) (ht : ∀ u, T t (u,0) = (u,0)) :
    ∃ h, ∀ u v, T t (u,v) = (u,B₀ h v) := by
  let r : Module.End ℝ D' := (LinearMap.snd ℝ D D').comp
    ((T t).toLinearMap.comp (LinearMap.inr ℝ D D'))
  have hr (v : D') : T t (0,v) = (0,r v) := Prod.ext (a.lower t ht v) rfl
  have hi : Function.Injective r := by
    intro x y he
    have e : T t (0,x) = T t (0,y) := by rw [hr,hr,he]
    have h := congrArg (T t⁻¹) e
    change (T t⁻¹*T t) (0,x) = (T t⁻¹*T t) (0,y) at h
    rw [← map_mul,inv_mul_cancel,map_one] at h
    exact (Prod.mk.inj h).2
  have hm (j : I) (x : D') : r (W.b j x) = W.b j (r x) := by
    have h := W.commute j t (0,x)
    simp only [map_zero,hr] at h
    exact (Prod.mk.inj h).2
  have hd (x y : D') : W.d (r x) (r y) = W.d x y := by
    have h := W.preserve t (0,x) (0,y)
    rw [hr,hr] at h
    exact sub_left_injective h
  let l := LinearEquiv.ofBijective r ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  obtain ⟨h,he⟩ := C'.full a.right l hm hd
  refine ⟨h,fun u v ↦ ?_⟩
  rw [show (u,v) = (u,(0:D')) + ((0:D),v) by simp,map_add,ht,hr,he]
  simp [l]
  rfl

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem action (g : A.G) (h : U.G) (x : D × D') :
    T (F.j g * F.ι h) x = (A₀ g x.1,B₀ h x.2) := by
  let d := F.d
  obtain ⟨v,rfl⟩ := C₀.e.surjective x
  have he : F.j g * F.ι h = d.j g * d.ι h := by rw [← F.left,← F.right]
  rw [he,C₀.action,a.decomposition]
  let v' : R.V := (R.native.defining.data.rep (d.j g * d.ι h)).val v
  exact (a.decomposition v').trans
    ((congrArg (fun x : A.V × U.V ↦ (C.e x.1,C'.e x.2)) (d.diagonal g h v)).trans
      (Prod.ext (C.action g _).symm (C'.action h _).symm))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a in
theorem diagonal
    (hP : ∀ t, t ∈ P ↔ ∀ u z, ∃ u' z', T t (plane Y u z) = plane Y u' z') :
    Diagonal Y P T F.j F.ι := by
  refine ⟨fun g u v ↦ ?_,fun h u v ↦ ?_,hP,fun g h ↦ ?_⟩
  · have he := a.action g 1 (u,v)
    rw [map_one,mul_one,map_one] at he
    exact he
  · have he := a.action 1 h (u,v)
    rw [map_one,one_mul,map_one] at he
    exact he
  · have he := F.d.blocks.commute F.phase.large.standard.line
      F.phase.source.standard.line F.d.signature F.phase.large.standard.faithful g h
    rwa [F.left,F.right] at he

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z] in
theorem image : W.Image R.native.K.subtype F.ι where
  ambient := C₀.full a.forms
  compact t ht := ⟨⟨t,(C₀.compact a.metric t).mpr ht⟩,fun _ ↦ rfl⟩
  fixed t ht := by
    obtain ⟨h,he⟩ := a.lift_fixed t ht
    refine ⟨h,fun x ↦ ?_⟩
    have hp := a.action 1 h x
    rw [map_one,one_mul,map_one] at hp
    exact hp.trans (he x.1 x.2).symm

include a in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem orthogonal : Orthogonal T R.native.K.subtype :=
  fun k ↦ (C₀.compact a.metric k).mp k.prop

include a in
omit [FiniteDimensional ℝ Z] in
theorem components (M : Hyperbolic.Space W.b) (hd : ∀ x y, W.d x y = M.form x y) :
    Diagonal.Components R.native.K.subtype T := by
  have := R.dk_compact
  have hk : {k : R.native.K | T (R.native.K.subtype k) = 1}.Finite :=
    (C₀.finite F.phase.large).preimage Subtype.val_injective.injOn
  exact W.components M hd a.image C₀.cont continuous_subtypeVal hk a.orthogonal

end SplitCoordinates
end BlockRow

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
