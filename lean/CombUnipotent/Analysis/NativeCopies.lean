import CombUnipotent.Analysis.NativeSymbol
import CombUnipotent.Analysis.IntegralFockType

/-!
# Compact type copies in the polynomial oscillator

An evaluation of a compact type intertwiner is homogeneous degree by
degree. A polynomial relation among intertwiners stays true when all
coefficients are translated together, so averaging replaces its
coefficients by invariants.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.PolynomialMotion

open MeasureTheory MvPolynomial Module OrbitFibre.Covariants
open scoped Classical

variable {K ι : Type} [Group K] [TopologicalSpace K]
  (r : PolynomialMotion K ι) {S : Submodule ℂ (K → ℂ)} (a : S)

def atKernel : Submodule ℂ (Pol ι) :=
  (copies S r.op).map (LinearMap.applyₗ a)

theorem postcompose (L : Module.End ℂ (Pol ι))
    (h : ∀ k p, L (r.op k p) = r.op k (L p)) {p} (hp : p ∈ r.atKernel a) :
    L p ∈ r.atKernel a := by
  obtain ⟨f, hf, rfl⟩ := hp
  refine ⟨L.comp f, ?_, rfl⟩
  intro k x y he
  simp only [LinearMap.comp_apply, hf k x y he, h]

theorem graded (d : ℕ) (p : Pol ι) (hp : p ∈ r.atKernel a) :
    homogeneousComponent d p ∈ r.atKernel a := by
  apply r.postcompose a _ _ hp
  intro k q
  have he (m : ℕ) (u : Slot ι m) :
      homogeneousComponent d (r.op k u.val) = r.op k (homogeneousComponent d u.val) := by
    rw [homogeneousComponent_of_mem u.property, homogeneousComponent_of_mem (r.degree k m u)]
    split <;> simp
  rw [← decompose q, map_sum, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ he m _

variable (hs : ∀ k f, f ∈ S → (fun j ↦ f (j*k)) ∈ S)
  {B : Finset (S →ₗ[ℂ] Pol ι)} (hB : ∀ b : B, b.val ∈ copies S r.op)
  {p : B → Pol ι} {x : S →ₗ[ℂ] Pol ι} (hx : x ∈ copies S r.op)
  (he : (∑ b, p b • b.val) = x)

include hs hB hx he

theorem translate (k : K) :
    (∑ b, r.op k (p b) * b.val a) = x a := by
  let c : S := ⟨_, hs k⁻¹ a.val a.prop⟩
  have hac (j : K) : a.val j = c.val (j*k) := by
    change a.val j = a.val (j*k*k⁻¹)
    rw [mul_inv_cancel_right]
  rw [hx k c a hac, ← he]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, r.product]
  exact Finset.sum_congr rfl fun b _ ↦ congrArg _ (hB b k c a hac)

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  [MeasurableMul K] (dk : Measure K) [IsProbabilityMeasure dk] [dk.IsMulLeftInvariant]

theorem average :
    (∑ b, (r.reynolds dk).avg (p b) * b.val a) = x a := by
  apply dual_ext
  intro L
  let F (b : B) := L.comp ((LinearMap.mul ℂ (Pol ι)).flip (b.val a))
  have hi (b : B) : Integrable (fun k ↦ F b (r.op k (p b))) dk :=
    ((r.finite _).scalar (F b)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [map_sum]
  calc
    _ = ∑ b, ∫ k, F b (r.op k (p b)) ∂dk :=
      Finset.sum_congr rfl (fun b _ ↦ mean_formula dk r.finite (p b) (F b))
    _ = ∫ k, ∑ b, F b (r.op k (p b)) ∂dk := (integral_finsetSum _ fun b _ ↦ hi b).symm
    _ = ∫ _ : K, L (x a) ∂dk := by
      apply integral_congr_ae
      filter_upwards with k
      rw [← r.translate a hs hB hx he k, map_sum]
      rfl
    _ = _ := by simp

end BMSZ.Analysis.SectionTen.Moment.Fock.PolynomialMotion
