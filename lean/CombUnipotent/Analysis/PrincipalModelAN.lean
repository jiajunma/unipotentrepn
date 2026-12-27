import CombUnipotent.Analysis.PrincipalModel
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Haar measure in the two root spaces of O*(6)

Writing the product as a_t n(x,z) puts the two dilation factors on the
left N-coordinate. The central shear is allowed to be any continuous
function of the horizontal coordinates.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model
open MeasureTheory MeasureTheory.Measure Real

abbrev RootSpace := (ℝ × Quat) × ℝ

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
  (D : Frame B K)

structure Roots where
  an : RootSpace ≃ₜ B
  shear : Quat → Quat → ℝ
  cont : Continuous (Function.uncurry shear)
  coord : ∀ p, D.u (an p) = p.1.1
  mul : ∀ t x z s y w, an ((t,x),z) * an ((s,y),w) =
    an ((t+s,exp (-s) • x+y), exp (-(2*s))*z+shear (exp (-s) • x) y+w)

namespace Roots
variable {D} (R : Roots D)

def horizontal : Measure Quat := addHaar

instance : IsAddHaarMeasure horizontal := by unfold horizontal; infer_instance

abbrev rootMeasure := ((volume : Measure ℝ).prod horizontal).prod (volume : Measure ℝ)

def left (t : ℝ) (x : Quat) (z : ℝ) (p : RootSpace) : RootSpace :=
  ((t+p.1.1,exp (-p.1.1) • x+p.1.2),
    exp (-(2*p.1.1))*z+R.shear (exp (-p.1.1) • x) p.1.2+p.2)

theorem left_preserving (t : ℝ) (x : Quat) (z : ℝ) :
    MeasurePreserving (R.left t x z) rootMeasure rootMeasure := by
  have h : MeasurePreserving (fun s : ℝ ↦ t+s) volume volume :=
    ⟨measurable_const_add _, map_add_left_eq_self _ _⟩
  have h' : MeasurePreserving (fun p : ℝ × Quat ↦ (t+p.1, exp (-p.1) • x+p.2))
      ((volume : Measure ℝ).prod horizontal) ((volume : Measure ℝ).prod horizontal) := by
    refine h.skew_product (g := fun s y ↦ exp (-s) • x+y) ?_ ?_
    · exact (show Continuous (fun p : ℝ × Quat ↦ exp (-p.1) • x+p.2) by fun_prop).measurable
    · exact Filter.Eventually.of_forall fun _ ↦ map_add_left_eq_self _ _
  refine h'.skew_product (g := fun p w ↦ exp (-(2*p.1))*z+R.shear (exp (-p.1) • x) p.2+w) ?_ ?_
  · have hc : Continuous (fun p : RootSpace ↦ R.shear (exp (-p.1.1) • x) p.1.2) :=
      R.cont.comp (show Continuous (fun p : RootSpace ↦ (exp (-p.1.1) • x,p.1.2)) by fun_prop)
    exact (show Continuous (fun p : RootSpace ↦
      exp (-(2*p.1.1))*z+R.shear (exp (-p.1.1) • x) p.1.2+p.2) by fun_prop).measurable
  · exact Filter.Eventually.of_forall fun _ ↦ map_add_left_eq_self _ _

variable [IsTopologicalGroup G] [MeasurableSpace B] [BorelSpace B]

def haar : Measure B := rootMeasure.map R.an

theorem invariant : IsMulLeftInvariant R.haar where
  map_mul_left_eq_self b := by
    obtain ⟨⟨⟨t,x⟩,z⟩,rfl⟩ := R.an.surjective b
    have h : (R.an ((t,x),z) * ·) ∘ R.an = R.an ∘ R.left t x z := by
      ext1 p
      exact R.mul _ _ _ _ _ _
    rw [haar,Measure.map_map (measurable_const_mul _) R.an.continuous.measurable,h,
      ← Measure.map_map R.an.continuous.measurable (R.left_preserving t x z).measurable,
      (R.left_preserving t x z).map_eq]

theorem isHaar : IsHaarMeasure R.haar where
  toIsMulLeftInvariant := R.invariant
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map rootMeasure R.an
  open_pos U hU h := by
    rw [haar,Measure.map_apply R.an.continuous.measurable hU.measurableSet]
    exact (hU.preimage R.an.continuous).measure_ne_zero _ (h.preimage R.an.surjective)

omit [IsTopologicalGroup G] in
theorem integral (f : B → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ b, f b ∂R.haar) = ∫ t : ℝ, ∫ x : Quat, ∫ z : ℝ, f (R.an ((t,x),z)) ∂volume ∂horizontal := by
  have hc : Continuous (f ∘ R.an) := hf.comp R.an.continuous
  have h : HasCompactSupport (f ∘ R.an) := by
    refine HasCompactSupport.intro
      ((show IsCompact (tsupport f) from hs).image R.an.symm.continuous) ?_
    intro p hp
    by_contra ht
    exact hp ⟨R.an p,subset_closure ht,R.an.symm_apply_apply _⟩
  have hi : Integrable (f ∘ R.an)
      rootMeasure :=
    hc.integrable_of_hasCompactSupport h
  rw [haar,integral_map R.an.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  exact (integral_prod _ hi).trans (integral_prod _ hi.integral_prod_left)

end Roots
end BMSZ.Analysis.Principal.Model
