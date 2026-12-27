import CombUnipotent.Analysis.SphericalRootsAxis

/-! # From a local chart at the identity to global coordinates on the contracting subgroup -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Filter Topology Real Grading

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Axis G R}

/-- Charts can be taken in the order of a product of root subgroups.
The inverse is required only near the identity. -/
structure Germ (A : Axis G R) (o : Order R n) where
  u : Coord n → G
  cont : Continuous u
  zero : u 0 = 1
  scale : ∀ t x, (A.a t)⁻¹ * u x * A.a t = u (dilate (w o t) x)
  v : G → Coord n
  left : ∀ᶠ x in 𝓝 0, v (u x) = x
  right : ∀ᶠ g in 𝓝 (1 : G), g ∈ A.N → u (v g) = g
  regular : ∀ᶠ g in 𝓝 (1 : G), ContinuousAt v g
  diff : ∃ D : Coord n × Coord n →L[ℝ] Coord n, HasStrictFDerivAt (fun p : Coord n × Coord n ↦ v (u p.1 * u p.2)) D 0

namespace Germ
variable (E : Germ A o)

theorem flow (s : ℝ) (x : Coord n) : A.flow s (E.u x) = E.u (δ o s x) :=
  E.scale _ _

theorem mem (x : Coord n) : E.u x ∈ A.N := by
  change Tendsto (fun s ↦ A.flow s (E.u x)) atTop (𝓝 1)
  simp only [E.flow]
  exact E.zero ▸ (E.cont.tendsto _).comp (shrink o x)

theorem injective : Function.Injective E.u := by
  intro x y he
  obtain ⟨s,hx,hy⟩ := (((shrink o x).eventually E.left).and
    ((shrink o y).eventually E.left)).exists
  have hz : E.u (δ o s x) = E.u (δ o s y) := by rw [← E.flow,he,E.flow]
  have ht : δ o s x = δ o s y := hx.symm.trans ((congrArg E.v hz).trans hy)
  ext i
  exact mul_left_cancel₀ (exp_pos _).ne' (congrFun ht i)

theorem recover (s : ℝ) {x : G} (hx : E.u (E.v (A.flow s x)) = A.flow s x) :
    E.u (δ o (-s) (E.v (A.flow s x))) = x := by
  rw [← E.flow,hx,Axis.flow,Axis.flow,neg_smul,A.neg,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]

theorem surjective : Function.Surjective (fun x ↦ (⟨E.u x,E.mem x⟩ : A.N)) := by
  intro g
  obtain ⟨s,h⟩ := ((A.limit g.property).eventually E.right).exists
  have hn : A.flow s g ∈ A.N := by
    simpa only [Axis.flow,A.neg,inv_inv] using A.normal g.property (-(s • height R))
  exact ⟨_,Subtype.ext (E.recover s (h hn))⟩

def equiv : Coord n ≃ A.N :=
  Equiv.ofBijective (fun x ↦ (⟨E.u x,E.mem x⟩ : A.N)) ⟨fun _ _ h ↦ E.injective (congrArg Subtype.val h),E.surjective⟩

theorem inv_val (x : A.N) : E.u (E.equiv.symm x) = x :=
  congrArg Subtype.val (E.equiv.apply_symm_apply x)

theorem inv_cont : Continuous E.equiv.symm := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht := A.limit x.property
  obtain ⟨s,hr,hh⟩ := (ht.eventually (E.regular.and (eventually_eventually_nhds.mpr E.right))).exists
  let f : A.N → G := fun g ↦ A.flow s g
  have hf : Continuous f :=
    (continuous_const.mul continuous_subtypeVal).mul continuous_const
  have hc : Continuous (δ o (-s)) :=
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  have hv : ContinuousAt E.v (f x) := hr
  have h := hc.continuousAt.comp (hv.comp (hf.continuousAt (x := x)))
  apply h.congr_of_eventuallyEq
  filter_upwards [(hf.tendsto x).eventually hh] with y hy
  have hn : f y ∈ A.N := by
    simpa only [f,Axis.flow,A.neg,inv_inv] using A.normal y.property (-(s • height R))
  exact E.injective ((E.recover s (hy hn)).trans (E.inv_val y).symm).symm

def coordinates : Coord n ≃ₜ A.N where
  toEquiv := E.equiv
  continuous_toFun := E.cont.subtype_mk _
  continuous_invFun := E.inv_cont

def law (p : Coord n × Coord n) : Coord n :=
  E.equiv.symm (E.equiv p.1 * E.equiv p.2)

theorem law_mul (x y : Coord n) : E.u (E.law (x,y)) = E.u x * E.u y :=
  E.inv_val _

theorem law_unit (x : Coord n) : E.law (x,0) = x := by
  apply E.injective
  rw [E.law_mul,E.zero,mul_one]

theorem law_scale (s : ℝ) (x y : Coord n) :
    E.law (δ o s x,δ o s y) = δ o s (E.law (x,y)) := by
  apply E.injective
  rw [E.law_mul,← E.flow,← E.flow,← E.flow,E.law_mul]
  simp only [Axis.flow,mul_assoc,mul_inv_cancel_left]

theorem law_smooth : ∃ D : Coord n × Coord n →L[ℝ] Coord n, HasStrictFDerivAt E.law D 0 := by
  obtain ⟨D,hD⟩ := E.diff
  refine ⟨D,hD.congr_of_eventuallyEq ?_⟩
  have ht : Tendsto (fun p : Coord n × Coord n ↦ E.u p.1 * E.u p.2)
      (𝓝 0) (𝓝 1) := by
    have h := ((E.cont.comp continuous_fst).mul (E.cont.comp continuous_snd)).tendsto 0
    simpa only [Pi.mul_def,Function.comp_def,Prod.fst_zero,Prod.snd_zero,E.zero,mul_one] using h
  filter_upwards [ht.eventually E.right] with p hp
  exact E.injective ((E.law_mul p.1 p.2).trans (hp (A.N.mul_mem (E.mem p.1) (E.mem p.2))).symm).symm

theorem triangular (h : Monotone (w o (height R))) (y : Coord n) :
    Triangular.Translates (fun x ↦ E.law (x,y)) :=
  Grading.triangular o h E.law_smooth.choose_spec E.law_unit E.law_scale y

end Germ
end BMSZ.Analysis.Positive.ClassicalRoots
