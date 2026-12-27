import CombUnipotent.Analysis.SphericalVectorUnitary
import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Haar measure in Iwasawa coordinates

For a unimodular group admitting a global factorization G = BK, taking the
inverse on the K-coordinate identifies the left B and right K translations
with the left translation action of K × B. Haar uniqueness then determines
the integral in these coordinates up to a positive scalar.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G]
  {B K : Subgroup G}

/-- In the application B = AN. Taking the inverse on K avoids opposite groups. -/
structure ANCoordinates (B K : Subgroup G) where
  split : (K × B) ≃ₜ G
  mul : ∀ k b, split (k, b) = (b : G) * (k : G)⁻¹

namespace ANCoordinates
variable (D : ANCoordinates B K)

def β (x : G) : B := (D.split.symm x).2
def κ (x : G) : K := (D.split.symm x).1⁻¹

theorem cont_β : Continuous D.β := D.split.symm.continuous.snd

theorem cont_κ [IsTopologicalGroup G] : Continuous D.κ := D.split.symm.continuous.fst.inv

theorem reconstruct (x : G) : (D.β x : G) * D.κ x = x := by
  unfold β κ
  rw [Subgroup.coe_inv, ← D.mul, Prod.mk.eta, D.split.apply_symm_apply]

theorem read (b : B) (k : K) : D.split.symm (b*k) = (k⁻¹,b) := by
  apply D.split.injective
  rw [D.split.apply_symm_apply, D.mul, Subgroup.coe_inv, inv_inv]

theorem read_β (b : B) (k : K) : D.β (b*k) = b := by
  simp only [β, D.read]

theorem read_κ (b : B) (k : K) : D.κ (b*k) = k := by
  simp only [κ, D.read, inv_inv]

theorem translate (p : K × B) (x : G) :
    D.split.symm ((p.2 : G) * x * (p.1 : G)⁻¹) = p * D.split.symm x := by
  apply D.split.injective
  rw [D.split.apply_symm_apply]
  change _ = D.split ((p * D.split.symm x).1, (p * D.split.symm x).2)
  rw [D.mul]
  simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  change _ = _ * ((D.β x : G) * ((D.κ x : G) * _))
  rw [← mul_assoc (D.β x : G), D.reconstruct]

variable [IsTopologicalGroup G] [SecondCountableTopology B]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace B] [BorelSpace B] (dg : Measure G) [dg.IsHaarMeasure]
  [dg.IsMulRightInvariant]

theorem invariant : IsMulLeftInvariant (dg.map D.split.symm) where
  map_mul_left_eq_self p := by
    rw [Measure.map_map (measurable_const_mul p) D.split.symm.continuous.measurable]
    have h : (p * ·) ∘ D.split.symm =
        D.split.symm ∘ (· * (p.1 : G)⁻¹) ∘ ((p.2 : G) * ·) := by
      ext1 x
      exact (D.translate p x).symm
    rw [h, ← Measure.map_map D.split.symm.continuous.measurable
      ((measurable_mul_const _).comp (measurable_const_mul _)),
      ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]

theorem haar : IsHaarMeasure (dg.map D.split.symm) where
  toIsMulLeftInvariant := D.invariant dg
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map dg D.split.symm
  open_pos U hU h := by
    rw [Measure.map_apply D.split.symm.continuous.measurable hU.measurableSet]
    exact (hU.preimage D.split.symm.continuous).measure_ne_zero _
      (h.preimage D.split.symm.surjective)

variable [SecondCountableTopology K] [LocallyCompactSpace B] [CompactSpace K]
  (db : Measure B) [db.IsHaarMeasure] (dk : Measure K) [dk.IsHaarMeasure]

omit [SecondCountableTopology B] [LocallyCompactSpace B]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace B] [BorelSpace B] in
theorem inverse_mean [IsProbabilityMeasure dk]
    (u : K → ℝ) (hu : Continuous u) :
    (∫ k : K, u k⁻¹ ∂dk) = ∫ k : K, u k ∂dk := by
  have hi : Integrable (fun z : K × K ↦ u (z.1⁻¹ * z.2)) (dk.prod dk) :=
    (hu.comp (continuous_fst.inv.mul continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h (t : K) : (∫ k : K, u (k⁻¹ * t) ∂dk) = ∫ k : K, u k⁻¹ ∂dk := by
    rw [← integral_mul_left_eq_self (fun k : K ↦ u (k⁻¹ * t)) t]
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have e := integral_integral_swap (f := fun k t : K ↦ u (k⁻¹*t)) hi
  simp only [integral_mul_left_eq_self, h, integral_const, probReal_univ, one_smul] at e
  exact e.symm

include D in
/-- The constant depends on measure normalizations and cancels in all
subsequent changes of variables. -/
theorem integral [IsProbabilityMeasure dk] : ∃ c : ℝ, 0 < c ∧ ∀ (f : G → ℝ), Continuous f → HasCompactSupport f →
    (∫ x, f x ∂dg) = c * ∫ k : K, ∫ b : B, f (b*k) ∂db ∂dk := by
  let ν := dg.map D.split.symm
  have : IsHaarMeasure ν := D.haar dg
  let μ := dk.prod db
  refine ⟨haarScalarFactor ν μ, haarScalarFactor_pos_of_isHaarMeasure _ _, ?_⟩
  intro f hf hfc
  have hc : Continuous (f ∘ D.split) := hf.comp D.split.continuous
  have hs : HasCompactSupport (f ∘ D.split) := by
    refine HasCompactSupport.intro
      ((show IsCompact (tsupport f) from hfc).image D.split.symm.continuous) ?_
    intro p hp
    by_contra ht
    exact hp ⟨D.split p, subset_closure ht, D.split.symm_apply_apply _⟩
  have h₁ : (∫ x, f x ∂dg) = ∫ p, (f ∘ D.split) p ∂ν := by
    unfold ν
    rw [integral_map D.split.symm.continuous.aemeasurable hc.aestronglyMeasurable]
    simp only [Function.comp_apply, D.split.apply_symm_apply]
  rw [h₁, integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport ν μ hc hs,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  congr 1
  unfold μ
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport hs)]
  simp only [Function.comp_apply, D.mul]
  apply inverse_mean dk (fun k : K ↦ ∫ b : B, f (b*k) ∂db)
  rw [← continuousOn_univ]
  apply continuousOn_integral_of_compact_support (f := fun k : K ↦ fun b : B ↦ f (b*k))
    ((show IsCompact (tsupport f) from hfc).image D.cont_β)
  · exact (hf.comp ((continuous_subtypeVal.comp continuous_snd).mul
      (continuous_subtypeVal.comp continuous_fst))).continuousOn
  intro k b _ hb
  by_contra h
  exact hb ⟨b*k, subset_closure h, D.read_β b k⟩

end ANCoordinates
end BMSZ.Analysis.Positive
