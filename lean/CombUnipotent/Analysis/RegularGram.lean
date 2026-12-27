import CombUnipotent.Analysis.RegularIntegrable

/-!
# The Gram integral against the regular representation

The change of variables g = x y⁻¹ uses only left translation and
inversion invariance. Neither weak containment nor an external
positivity theorem is used here.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  (π : Action G P) (hπ : ∀ z, Continuous (fun g ↦ π g z)) {f h : G → ℂ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem regular_identity (u v : P) (f h : G → ℂ) (x y : G) :
    coeff π u v (x * y⁻¹) * (star (f x) * h ((x * y⁻¹)⁻¹ * x)) =
      ⟪f x • π x⁻¹ u,h y • π y⁻¹ v⟫_ℂ := by
  have he : ⟪π x⁻¹ u,π y⁻¹ v⟫_ℂ = coeff π u v (x * y⁻¹) := by
    rw [← (π x).inner_map_map]
    have hu : π x (π x⁻¹ u) = u := by
      change (π x * π x⁻¹) u = u
      rw [← map_mul,mul_inv_cancel,map_one]
      rfl
    rw [hu,coeff,map_mul]
    rfl
  rw [inner_smul_left,inner_smul_right,he,show (x * y⁻¹)⁻¹ * x = y by group]
  change _ * (conj (f x) * h y) = conj (f x) * _
  ring

include hπ in
theorem regular_vector_integrable (u : P) (hf : Continuous f ∧ HasCompactSupport f) :
    Integrable (fun x ↦ f x • π x⁻¹ u) dg := by
  apply (hf.1.smul ((hπ u).comp continuous_inv)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (show IsCompact (tsupport f) from hf.2)
  intro x hx
  have he : f x = 0 := not_ne_iff.mp fun h ↦ hx (subset_closure h)
  simp [he]

variable [CompleteSpace P]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [dg.IsHaarMeasure] in
theorem regular_inner_left {F : G → P} (hf : Integrable F dg) (v : P) :
    (∫ x, ⟪F x,v⟫_ℂ ∂dg) = ⟪∫ x, F x ∂dg,v⟫_ℂ := by
  calc
    _ = ∫ x, conj ⟪v,F x⟫_ℂ ∂dg := by simp only [inner_conj_symm]
    _ = _ := by rw [integral_conj,integral_inner hf,inner_conj_symm]

variable [LocallyCompactSpace G] [SecondCountableTopology G] [dg.IsInvInvariant]
include hπ

theorem regular_pair (u v : P) (hf : Continuous f ∧ HasCompactSupport f)
    (hh : Continuous h ∧ HasCompactSupport h) :
    (∫ g, coeff π u v g * regCoeff dg f h g ∂dg) =
      ⟪∫ x, f x • π x⁻¹ u ∂dg, ∫ y, h y • π y⁻¹ v ∂dg⟫_ℂ := by
  let A := fun g x ↦ coeff π u v g * (star (f x) * h (g⁻¹*x))
  have h₁ := regular_vector_integrable dg π hπ u hf
  have h₂ := regular_vector_integrable dg π hπ v hh
  calc
    _ = ∫ g, ∫ x, A g x ∂dg ∂dg := by simp only [A,regCoeff,integral_const_mul]
    _ = ∫ x, ∫ g, A g x ∂dg ∂dg :=
      integral_integral_swap (regular_pair_integrable dg π hπ u v hf hh)
    _ = ∫ x, ∫ y, A (x * y⁻¹) x ∂dg ∂dg := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      exact ((integral_inv_eq_self (fun y ↦ A (x*y) x) dg).trans
        (integral_mul_left_eq_self (μ := dg) (fun g ↦ A g x) x)).symm
    _ = _ := by
      simp only [A,regular_identity,integral_inner h₂,regular_inner_left dg h₁]

variable {r : ℕ}

theorem regular_gram_eq (u : Fin r → P) (f : Fin r → G → ℂ)
    (hf : ∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) :
    (∫ g, ∑ i, ∑ j, coeff π (u i) (u j) g * regCoeff dg (f i) (f j) g ∂dg) =
      ((‖∑ i, ∫ x, f i x • π x⁻¹ (u i) ∂dg‖ : ℂ) ^ 2) := by
  let A := fun i j g ↦ coeff π (u i) (u j) g * regCoeff dg (f i) (f j) g
  have hi (i j) : Integrable (A i j) dg :=
    regular_integrable dg π hπ (u i) (u j) (hf i) (hf j)
  refine Eq.trans ?_ (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
    (∑ i, ∫ x, f i x • π x⁻¹ (u i) ∂dg))
  rw [sum_inner,
    integral_finsetSum Finset.univ (f := fun i g ↦ ∑ j, A i j g)
      (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum,integral_finsetSum Finset.univ (fun j _ ↦ hi i j)]
  exact Finset.sum_congr rfl fun j _ ↦ regular_pair dg π hπ (u i) (u j) (hf i) (hf j)

theorem regular_gram (u : Fin r → P) (f : Fin r → G → ℂ)
    (hf : ∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) :
    Nonnegative (∫ g, ∑ i, ∑ j, coeff π (u i) (u j) g * regCoeff dg (f i) (f j) g ∂dg) := by
  rw [regular_gram_eq dg π hπ u f hf,← Complex.ofReal_pow]
  exact ⟨sq_nonneg _,rfl⟩

end BMSZ.Analysis.Positive
