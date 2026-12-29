import CombUnipotent.AC.Cramer
import CombUnipotent.Analysis.IntegralFibreSections
import CombUnipotent.AC.Separation
import CombUnipotent.Homogeneous.RatioDescent

/-! # Evaluation of invariant sections at a point of an affine homogeneous space -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment ClassicalSpace ClassicalSpace.PolarOrbit
open CoverRing Homogeneous
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
  {Q : ClassicalSpace V} (s : Cover G Q)

namespace Evaluation.Action
variable {A X : Type} [CommRing A] [Algebra ℂ A]
  [AddCommGroup X] [Module ℂ X] [Module A X]
  (D : Action G A X) (hr : Rational s (fun g ↦ (D.r g).toLinearEquiv.toLinearMap))

def pull : A →ₐ[ℂ] ring s :=
  (AlgHom.pi D.point).codRestrict (ring s)
    (fun a ↦ CoverRing.rational s hr a D.z.toLinearMap)

theorem pull_apply (g : G) (a : A) : atPoint s g (D.pull s hr a) = D.point g a := rfl

theorem pull_inj [Algebra.FiniteType ℂ A] [IsReduced A] : Function.Injective (D.pull s hr) := by
  intro a b h
  apply sub_eq_zero.mp
  apply D.detect
  intro g
  rw [map_sub,← D.pull_apply s hr,← D.pull_apply s hr,h,sub_self]

theorem preserves {g : G} (hg : ∀ a, D.point g a = D.z a)
    {x : X} (hx : x ∈ sub D.z X) : D.k g x ∈ sub D.z X := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    rw [D.semi]
    apply Submodule.smul_mem_smul _ Submodule.mem_top
    apply RingHom.mem_ker.mpr
    exact (hg a).trans (RingHom.mem_ker.mp ha)
  intro x y hx hy
  rw [map_add]
  exact Submodule.add_mem _ hx hy

variable [IsScalarTower ℂ A X] {v : X}
  (hv : ∀ g, (∀ a, D.point g a = D.z a) → D.k g v - v ∈ sub D.z X)

include hv in
theorem same_fibre {g h : G} (he : ∀ a, D.point g a = D.point h a)
    (w : X) (hw : D.value g w = out D.z X v) : D.value h w = out D.z X v := by
  have ht (a) : D.point (h*g⁻¹) a = D.z a := by
    rw [point_mul,← he,← point_mul,mul_inv_cancel,point_one]
  have hm : D.k g w - v ∈ sub D.z X := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change out D.z X (D.k g w - v) = 0
    rw [map_sub,sub_eq_zero]
    exact hw
  have hs := Submodule.add_mem _ (D.preserves ht hm) (hv _ ht)
  rw [map_sub,← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right,sub_add_sub_cancel] at hs
  change out D.z X (D.k h w) = out D.z X v
  rw [← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hs

variable [Module.Finite A X] {a : A} {b : Fin (finrank ℂ (space D.z X)) → X}
  (hb : ∀ x : X, a • x ∈ Submodule.span A (Set.range b))

include hv hb in
theorem same_coefficients {g h : G} (he : ∀ a, D.point g a = D.point h a)
    (ha : D.point h a ≠ 0) {c t : Fin (finrank ℂ (space D.z X)) → ℂ}
    (hc : ∑ i, c i • D.value g (b i) = out D.z X v)
    (ht : ∑ i, t i • D.value h (b i) = out D.z X v) : c = t := by
  apply (D.frame_independent hb ha).fintypeLinearCombination_injective
  have e := D.same_fibre hv he (∑ i, c i • b i) (by simpa only [map_sum,map_smul] using hc)
  simp only [map_sum,map_smul] at e
  exact e.trans ht.symm

omit [Module.Finite A X] in
/-- Clear the descended coefficients and multiply once more by the
denominator so the equality also holds off the principal open. -/
theorem clear (b : Fin (finrank ℂ (space D.z X)) → X) (v : space D.z X)
    (c : A) (u : Fin (finrank ℂ (space D.z X)) → A)
    (h : ∀ g, D.point g c ≠ 0 →
      ∑ i, (D.point g (u i) / D.point g c) • D.value g (b i) = v) :
    c*c ∈ D.multipliers v := by
  refine ⟨c • ∑ i, u i • b i,fun g ↦ ?_⟩
  rw [value_smul,map_mul,mul_smul]
  by_cases hc : D.point g c = 0
  · rw [hc,zero_smul,zero_smul]
  congr 1
  rw [map_sum,← h g hc,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [value_smul,smul_smul,mul_div_cancel₀ _ hc]

variable [Algebra.FiniteType ℂ A] [IsReduced A]

include hv hr in
theorem from_ratios (hs : ClassicalCover s) (hk : Rational s D.k) :
    ∃ a ∈ D.multipliers (out D.z X v), a ≠ 0 := by
  let _ := CoverRing.finite s
  obtain ⟨b,a,ha,hb⟩ := D.lift
  obtain ⟨p,hp,hn⟩ := component (show a ≠ 0 from fun e ↦ one_ne_zero (ha.symm.trans
    (by rw [e,map_zero])))
  obtain ⟨d,f,hf⟩ := D.ratios s hk hb (out D.z X v)
  let π := D.pull s hr
  have hd : GoodDenominator π a d := by
    intro x hx
    obtain ⟨g,rfl⟩ := character hs x
    exact (hf g hx).1
  have hc (i) : ConstantRatio π a d (f i) := by
    intro x y hx he
    obtain ⟨g,rfl⟩ := character hs x
    obtain ⟨h,rfl⟩ := character hs y
    have hy : D.point h a ≠ 0 := (he a) ▸ hx
    obtain ⟨hg,h₁⟩ := hf g hx
    obtain ⟨hh,h₂⟩ := hf h hy
    have e := congrFun (D.same_coefficients hv hb he hy h₁ h₂) i
    rw [mul_comm (atPoint s g d)]
    exact (div_eq_div_iff hg hh).mp e
  obtain ⟨c,hc,u,_,hu⟩ := open_ratios π a d p hp f (D.pull_inj s hr) hn hd hc
  refine ⟨c*c,D.clear b _ c u ?_,?_⟩
  · intro g hg
    obtain ⟨ht,_,he⟩ := hu (atPoint s g) hg
    have he' (i) : atPoint s g (f i) / atPoint s g d = D.point g (u i) / D.point g c := he i
    simp_rw [← he']
    exact (hf g ht).2
  exact fun e ↦ (p.isPrime.mul_notMem hc hc) (e.symm ▸ p.asIdeal.zero_mem)

end Evaluation.Action

/-- JAMS 8.14 for the full affine classical cover, on all its components.
Evaluation at a base point is bijective on invariant sections. -/
theorem homogeneous_evaluation : HomogeneousEvaluation s := by
  intro hs A _ _ _ _ r hr z ht X _ _ _ _ _ k hk he v hv
  let D : Evaluation.Action G A X := ⟨r,z,ht,k,he⟩
  exact D.unique_of_multiplier v (D.from_ratios s hr hv hs hk)

namespace Evaluation.Action
open OrbitFibre
variable {A X : Type} [CommRing A] [Algebra ℂ A] [AddCommGroup X] [Module ℂ X]
  [Module A X] (D : Action G A X)

def stabilizer : Subgroup G where
  carrier := {g | ∀ a, D.point g a = D.z a}
  one_mem' := D.point_one
  mul_mem' {g h} hg hh a := (D.point_mul g h a).trans ((hg _).trans (hh a))
  inv_mem' {g} hg a := by
    have he := hg (D.r g⁻¹ a)
    rw [← point_mul,mul_inv_cancel,point_one] at he
    exact he.symm

variable [IsScalarTower ℂ A X]

def onFibre : D.stabilizer →* Module.End ℂ (space D.z X) where
  toFun g := ((sub D.z X).restrictScalars ℂ).mapQ ((sub D.z X).restrictScalars ℂ)
    (D.k g.val) (fun _ hx ↦ D.preserves g.prop hx)
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (sub D.z X).mkQ_surjective v
    exact D.value_one x
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := (sub D.z X).mkQ_surjective v
    exact D.value_mul g.val h.val x

theorem onFibre_out (g : D.stabilizer) (x : X) :
    D.onFibre g (out D.z X x) = out D.z X (D.k g.val x) := rfl

def evaluate : fixed D.k →ₗ[ℂ] fixed D.onFibre :=
  ((out D.z X).comp (fixed D.k).subtype).codRestrict (fixed D.onFibre) (by
    intro x g
    change D.onFibre g (out D.z X x.val) = out D.z X x.val
    rw [onFibre_out,x.prop g.val])

/-- The map agrees with the section-model evaluation used on joint fibres. -/
theorem evaluate_sections (S : Sections D.k D.onFibre (out D.z X)) :
    D.evaluate = S.evaluate := rfl

variable [Algebra.FiniteType ℂ A] [IsReduced A] [Module.Finite A X]
  (hs : ClassicalCover s) (hr : Rational s (fun g ↦ (D.r g).toLinearEquiv.toLinearMap))
  (hk : Rational s D.k)

include hs hr hk in
theorem bijective : Function.Bijective D.evaluate := by
  constructor
  · intro x y h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply D.separated
    intro g
    rw [map_sub]
    change out D.z X (D.k g x.val) - out D.z X (D.k g y.val) = _
    rw [x.prop g,y.prop g,sub_eq_zero]
    exact congrArg Subtype.val h
  intro v
  obtain ⟨y,hy⟩ := (sub D.z X).mkQ_surjective v.val
  change out D.z X y = v.val at hy
  have hv (g : G) (hg : ∀ a, D.z (D.r g a) = D.z a) :
      D.k g y - y ∈ sub D.z X := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change out D.z X (D.k g y - y) = 0
    rw [map_sub,← D.onFibre_out (⟨g,hg⟩ : D.stabilizer),hy,sub_eq_zero]
    exact v.prop _
  obtain ⟨w,⟨hw,he⟩,_⟩ := homogeneous_evaluation s hs A D.r hr D.z D.transitive X D.k hk D.semi y hv
  refine ⟨⟨w,hw⟩,Subtype.ext ?_⟩
  change out D.z X w = v.val
  rw [← hy,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr he

def evaluationEquiv : fixed D.k ≃ₗ[ℂ] fixed D.onFibre :=
  LinearEquiv.ofBijective D.evaluate (D.bijective s hs hr hk)

theorem evaluationEquiv_apply (v : fixed D.k) :
    (D.evaluationEquiv s hs hr hk v).val = out D.z X v.val := rfl

end Evaluation.Action
end BMSZ.AC
