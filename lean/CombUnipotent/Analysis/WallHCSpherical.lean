import CombUnipotent.Analysis.WallHCIntegral
import CombUnipotent.Analysis.SphericalVectorIwasawa

/-! # Wall upper bound from a compact flag law and the four root blocks -/

noncomputable section
namespace BMSZ.Analysis.WallHC
open Real Set MeasureTheory

def Flag.coords (F : Flag) : box := ⟨(F.s,F.b,F.r),
  ⟨F.s₀,F.s₂⟩,⟨F.b₀,F.b₁⟩,F.r₀,F.r₁⟩

variable {K : Type*} [MeasurableSpace K] {dk : Measure K} {d : ℕ}

/-- The external compact-orbit measure formula. No regularity of the
direction coordinate at a vanishing expanding row is assumed. -/
structure Law (dk : Measure K) (d : ℕ) where
  frame : K → Flag
  measurable : Measurable fun k ↦ (frame k).coords
  normal : ℝ
  pos : 0 < normal
  formula : ∀ f : Variables → ℝ, ContinuousOn f box →
    (∫ k, f (frame k).coords.val ∂dk) = normal * ∫ x in box, density d x * f x

namespace Law
variable (L : Law dk d) [IsFiniteMeasure dk]

def constant (L : Law dk d) : ℝ := L.normal * (2 * (36 * 4^d) * 4^3)

omit [IsFiniteMeasure dk] in
theorem constant_pos : 0 < L.constant := by
  have := L.pos
  unfold constant
  positivity

theorem integrable {f : Variables → ℝ} (hf : ContinuousOn f box) :
    Integrable (fun k ↦ f (L.frame k).coords.val) dk := by
  obtain ⟨B,hB⟩ := box_compact.exists_bound_of_continuousOn hf
  have hc : Continuous fun x : box ↦ f x.val := continuousOn_iff_continuous_domRestrict.mp hf
  exact (integrable_const B).mono' (hc.measurable.comp L.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ hB _ (L.frame k).coords.property)

theorem upper (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (w : K → ℝ) (hw : ∀ k, 0 < w k)
    (h : ∀ k, ∃ D : (L.frame k).Diagonal t,
      D.x ^ (2*(4+d)) * D.y ^ (2*d) * w k ^ 2 = 1) :
    (∫ k, w k ∂dk) ≤ L.constant * (1+t)^3 * exp (-(4+d)*t) := by
  have hm : ∀ k, w k ≤ test d t (L.frame k).coords.val := by
    intro k
    obtain ⟨D,hD⟩ := h k
    exact D.upper ht d (hw k) hD
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun k ↦ (hw k).le)
    (L.integrable (test_cont d t)) (Filter.Eventually.of_forall hm)).trans ?_
  rw [L.formula _ (test_cont d t)]
  refine (mul_le_mul_of_nonneg_left (integral_test hd ht) L.pos.le).trans_eq ?_
  unfold growthFactor constant
  ring

end Law
end BMSZ.Analysis.WallHC

namespace BMSZ.Analysis.WallHC
open Real MeasureTheory MeasureTheory.Measure BMSZ.Analysis.Positive

/-- Expanding root spaces of the two systems have dimensions 4,4,d,d. -/
def rootProduct (d : ℕ) (x y : ℝ) : ℝ :=
  (x/y)^4 * (x*y)^4 * (x^2)^d * (y^2)^d

theorem rootProduct_eq (d : ℕ) {x y : ℝ} (hy : 0 < y) :
    rootProduct d x y = x ^ (2*(4+d)) * y ^ (2*d) := by
  rw [rootProduct, Nat.mul_add,pow_add,pow_mul x 2 d,pow_mul y 2 d]
  field_simp
  ring

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B] [MeasurableSpace K]
  {dk : Measure K} {d : ℕ} {D : ANCoordinates B K} {a : ℝ → G}

/-- The diagonal entries of the inverse Iwasawa factor are read by
its first two Gram volumes. Only the raw root product is assumed. -/
structure Wall (D : ANCoordinates B K) (dk : Measure K) (d : ℕ) (a : ℝ → G)
    extends Law dk d where
  diagonal : ∀ t : ℝ, 0 ≤ t → ∀ k : K, ∃ E : (frame k).Diagonal t,
    (modularCharacter (D.β ((k:G)*a t))⁻¹ : ℝ) = rootProduct d E.x E.y

variable [IsProbabilityMeasure dk]

theorem Wall.upper (W : Wall D dk d a) (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    D.sphericalFunction dk (a t) ≤ W.toLaw.constant * (1+t)^3 * exp (-(4+d)*t) := by
  refine W.toLaw.upper hd ht (fun k ↦ D.weight ((k:G) * a t)) (fun _ ↦ D.weight_pos _) ?_
  intro k
  obtain ⟨E,he⟩ := W.diagonal t ht k
  refine ⟨E,?_⟩
  rw [← rootProduct_eq d E.y_pos,← he,D.weight_sq,← NNReal.coe_mul,← map_mul,
    inv_mul_cancel,map_one,NNReal.coe_one]

theorem Wall.sp (W : Wall D dk 3 a) {t : ℝ} (ht : 0 ≤ t) :
    D.sphericalFunction dk (a t) ≤ W.toLaw.constant * (1+t)^3 * exp (-7*t) := by
  simpa only [Nat.cast_ofNat,show -(4+3 : ℝ) = -7 by norm_num] using W.upper (by decide) ht

theorem Wall.ostar (W : Wall D dk 1 a) {t : ℝ} (ht : 0 ≤ t) :
    D.sphericalFunction dk (a t) ≤ W.toLaw.constant * (1+t)^3 * exp (-5*t) := by
  simpa only [Nat.cast_one,show -(4+1 : ℝ) = -5 by norm_num] using W.upper (by decide) ht

end BMSZ.Analysis.WallHC
