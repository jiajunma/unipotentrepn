import CombUnipotent.Analysis.NativeRallisBlockForms

/-! # The middle charts, compact stabilizers and lifted rotations -/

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

namespace SplitCoordinates
variable {C C' C₀ W F} (a : F.SplitCoordinates C C' C₀ W)
open Cayley OneParam Filter
attribute [local instance] locally
variable (hd : ∀ x y, W.d x y = M.form x y) {G₀ : Type*} [Group G₀]
  {i₁ : G₀ →* A.G} {j₁ : G₀ →* U.native.K}
  (hY : Stabilizers Y i₁ j₁)

def form := (W.smallForm M).compl₁₂ Y.j.toLinearMap Y.j.toLinearMap

include hd in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem form_eq (x y) : form (W := W) M x y = W.u x y := by
  change W.smallForm M (Y.j x) (Y.j y) = _
  rw [W.small_apply M hd]
  simpa using W.split x y 0 0

include hd D₀ in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem left_preserves (g : A.G) : Cayley.group (form (W := W) M) W.a (A₀ g) := by
  constructor
  · intro x y
    have h := W.preserve (F.j g) (x,0) (y,0)
    rw [D₀.left,D₀.left] at h
    rw [form_eq M hd,form_eq M hd]
    exact sub_right_injective h
  · intro n x
    have h := W.commute n (F.j g) (x,0)
    rw [D₀.left,D₀.left] at h
    exact congrArg Prod.fst h

include a hd D₀ hj hY in
omit [FiniteDimensional ℝ Z] in
theorem source_chart :
    ∃ u : lie (form (W := W) M) W.a → A.G, Extension.Product {d | OpenCell.Compact.Direction d} u ∧
      Nonempty (Extension.MatrixFrame A₀ u) := by
  have hk := C.finite F.phase.source
  have hA := proper_matrix A₀ C.cont
    (closed_middle Y hY (W.closed_right M hj hd D₀ a.image)) hk.isCompact
  apply full_chart A₀ (lie (form (W := W) M) W.a) hk _ hA
  · have ht : Tendsto A₀ (𝓝 1) (𝓝 1) := by simpa using hA.continuous.tendsto 1
    filter_upwards [ht.eventually near_read] with g hg
    exact group_back _ _ _ (left_preserves M D₀ hd g) hg.1
  · intro X hX t
    have h := exp_preserves _ _ X hX t
    let L := NormedSpace.exp (t • X)
    let e := LinearEquiv.ofBijective L.toLinearMap (exp_bijective (t • X))
    have he : C.Forms W.u W.a := by
      obtain ⟨n,hn,_⟩ := a.imag
      obtain ⟨j,hj,_⟩ := a.real
      exact ⟨a.source,⟨n,hn⟩,j,hj⟩
    obtain ⟨g,hg⟩ := C.full he e h.2 (fun x y ↦ by
      rw [← form_eq M hd,← form_eq M hd]
      exact h.1 x y)
    exact ⟨g,ContinuousLinearMap.ext hg⟩

variable {j₂ : A.native.K →* U.native.K}
  (h₂ : Stabilizers Y A.native.K.subtype j₂)

include a hd D₀ hj h₂ in
omit [FiniteDimensional ℝ Z] in
theorem continuous :
    Continuous F.j ∧ Continuous m₀ ∧ Continuous j₂ := by
  have hm : Continuous (B₀ ∘ m₀) := by
    simp_rw [Function.comp_def,← extend_action Y]
    exact (continuous_const.clm_comp
      (C.cont.clm_comp continuous_const)).add continuous_const
  have ha : Continuous (T ∘ F.j) := by
    apply continuous_clm_apply.mpr
    intro x
    simp only [Function.comp_apply,D₀.left]
    exact (C.cont.clm_apply continuous_const).prodMk continuous_const
  have hc := W.proper_ambient M hj hd a.image C₀.cont (C₀.finite F.phase.large).isCompact
  have he := proper_matrix B₀ C'.cont (W.closed_right M hj hd D₀ a.image)
    (C'.finite F.phase.target).isCompact
  obtain ⟨u,hu,⟨hv⟩⟩ := a.source_chart M hj D₀ hd h₂
  have := FiniteDimensional.completeSpace ℝ ↥(lie (form (W := W) M) W.a)
  have h₁ := Direction.hom hc.isClosedMap (C₀.small F.phase.large) ha C.cont hu hv
  have hm₂ := Direction.hom he.isClosedMap (C'.small F.phase.target) hm C.cont hu hv
  refine ⟨h₁,hm₂,continuous_induced_rng.mpr ?_⟩
  exact (hm₂.comp continuous_subtypeVal).congr (fun l ↦ h₂.inclusion l)

open ContinuousLinearMap

omit [FiniteDimensional ℝ Z] in
include a in
theorem maps_compact {g : A.G} (hg : g ∈ A.native.K) : m₀ g ∈ U.native.K := by
  let u := adjoint Y.j.toContinuousLinearMap
  let v := fun x ↦ x - Y.j (u x)
  have h₁ (x : D') (w : D) : ⟪v x,Y.j w⟫_ℝ = 0 := by
    rw [show v x = _ from rfl,inner_sub_left,Y.j.inner_map_map]
    exact sub_eq_zero.mpr (adjoint_inner_left Y.j.toContinuousLinearMap w x).symm
  have h₂ (x : D') (w : D) : ⟪Y.j w,v x⟫_ℝ = 0 := by rw [real_inner_comm,h₁]
  have h₃ (x y : D) : ⟪A₀ g x,A₀ g y⟫_ℝ = ⟪x,y⟫_ℝ :=
    (C.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₁ g).mp hg x y
  apply (C'.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₂ _).mpr
  intro x y
  rw [show B₀ (m₀ g) = _ from (extend_action Y g).symm,extend_apply,extend_apply]
  change ⟪Y.j (A₀ g (u x)) + v x,Y.j (A₀ g (u y)) + v y⟫_ℝ = ⟪x,y⟫_ℝ
  have hh (z) : Y.j (u z) + v z = z := add_sub_cancel ..
  conv_rhs => rw [← hh x,← hh y]
  simp only [inner_add_left,inner_add_right,h₁,h₂,Y.j.inner_map_map,h₃]

def inclusion (a : F.SplitCoordinates C C' C₀ W) : A.native.K →* U.native.K :=
  (m₀.comp A.native.K.subtype).codRestrict U.native.K (fun g ↦ a.maps_compact g.prop)

omit [FiniteDimensional ℝ Z] in
theorem stabilizers (a : F.SplitCoordinates C C' C₀ W)
    (hflag : ∀ h, (∀ z, ∃ w, B₀ h (Y.l z) = Y.l w) → h ∈ Q.P) :
    Stabilizers Y A.native.K.subtype a.inclusion where
  flag := hflag
  compact g h := by
    obtain ⟨e,he⟩ := h
    refine ⟨⟨g,(C.compact (B := fun x y ↦ ⟪x,y⟫_ℝ) a.metric₁ g).mpr ?_⟩,rfl⟩
    intro x y
    rw [he,he,e.inner_map_map]
  inclusion _ := rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a hd in
theorem quarter (x : U.V) : M.R (C'.e x) = C'.e (U.space.L x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨v,rfl⟩ := C'.e.surjective y
  change M.form (C'.e v) (C'.e x) = _
  rw [← hd,a.target,a.metric₂,ClassicalSpace.h,U.space.L_sq]
  have hr : (U.space.h (U.space.L x) v).re = (U.space.h v (U.space.L x)).re := by
    rw [← a.metric₂,← a.metric₂,real_inner_comm]
  rw [show (U.space.B (U.space.d • x) (U.space.J v)).re =
      (U.space.h (U.space.L x) v).re by rw [ClassicalSpace.h,U.space.L_sq],
    hr,ClassicalSpace.h,U.space.comm,U.space.B_L]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a hd in
theorem isometry (x y : D') : ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ := by
  obtain ⟨x,rfl⟩ := C'.e.surjective x
  obtain ⟨y,rfl⟩ := C'.e.surjective y
  rw [a.quarter M hd,a.quarter M hd,a.metric₂,a.metric₂,
    ClassicalSpace.h,ClassicalSpace.h,U.space.comm,U.space.B_L]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
include a hd in
theorem middle (u : D) : ∃ y, M.R (Y.j u) = Y.j y := by
  obtain ⟨x,rfl⟩ := C.e.surjective u
  let y := C.e (A.space.L x)
  have he : ⟪y,y⟫_ℝ = ⟪C.e x,C.e x⟫_ℝ := by
    unfold y
    rw [a.metric₁,a.metric₁,ClassicalSpace.h,ClassicalSpace.h,A.space.comm,A.space.B_L]
  have he' : ⟪M.R (Y.j (C.e x)),Y.j y⟫_ℝ = ⟪C.e x,C.e x⟫_ℝ := by
    change M.form (Y.j y) (Y.j (C.e x)) = _
    have h := W.split y (C.e x) 0 0
    rw [map_zero,add_zero,add_zero] at h
    rw [← hd,h,a.metric₁]
    exact a.source (A.space.L x) x
  refine ⟨y,sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_)⟩
  rw [inner_sub_left,inner_sub_right,inner_sub_right,a.isometry M hd,he',
    real_inner_comm (M.R (Y.j (C.e x))) (Y.j y),he',Y.j.inner_map_map,Y.j.inner_map_map,he]
  ring

end SplitCoordinates
end BlockRow

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
