import CombUnipotent.Analysis.RegularGram

/-!
# Finite multiplicities in regular approximants

Different approximants can use different finite index types. No
bound on the number of summands is used in the positivity statement.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  (π : Action G P) (hπ : ∀ z, Continuous (fun g ↦ π g z))
  {r : ℕ} {ι : Type*} [Fintype ι]

theorem regCoeff_sum_continuous {f h : ι → G → ℂ}
    (hf : ∀ a, Continuous (f a) ∧ HasCompactSupport (f a))
    (hh : ∀ a, Continuous (h a) ∧ HasCompactSupport (h a)) :
    Continuous (fun g ↦ ∑ a, regCoeff dg (f a) (h a) g) :=
  continuous_finsetSum _ (fun a _ ↦ regCoeff_continuous dg (hf a) (hh a))

include hπ

theorem regular_sum_integrable (u v : P) {f h : ι → G → ℂ}
    (hf : ∀ a, Continuous (f a) ∧ HasCompactSupport (f a))
    (hh : ∀ a, Continuous (h a) ∧ HasCompactSupport (h a)) :
    Integrable (fun g ↦ coeff π u v g * ∑ a, regCoeff dg (f a) (h a) g) dg := by
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ (fun a _ ↦ regular_integrable dg π hπ u v (hf a) (hh a))

variable [CompleteSpace P] [LocallyCompactSpace G] [SecondCountableTopology G]
  [dg.IsInvInvariant]

theorem regular_sum_gram_eq (u : Fin r → P) (f : Fin r → ι → G → ℂ)
    (hf : ∀ i a, Continuous (f i a) ∧ HasCompactSupport (f i a)) :
    (∫ g, ∑ i, ∑ j, coeff π (u i) (u j) g * ∑ a, regCoeff dg (f i a) (f j a) g ∂dg) =
      ∑ a, ((‖∑ i, ∫ x, f i a x • π x⁻¹ (u i) ∂dg‖ : ℂ) ^ 2) := by
  let B := fun a i j g ↦ coeff π (u i) (u j) g * regCoeff dg (f i a) (f j a) g
  let A := fun a g ↦ ∑ i, ∑ j, B a i j g
  have hi (a : ι) : Integrable (A a) dg := by
    refine integrable_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ ?_))
    exact regular_integrable dg π hπ (u i) (u j) (hf i a) (hf j a)
  have hz (g : G) :
      (∑ i, ∑ j, coeff π (u i) (u j) g * ∑ a, regCoeff dg (f i a) (f j a) g) =
      ∑ a, A a g := by
    simp only [A,B,Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [hz]
  rw [integral_finsetSum Finset.univ (fun a _ ↦ hi a)]
  exact Finset.sum_congr rfl fun a _ ↦ regular_gram_eq dg π hπ u (fun i ↦ f i a) (fun i ↦ hf i a)

theorem regular_sum_gram (u : Fin r → P) (f : Fin r → ι → G → ℂ)
    (hf : ∀ i a, Continuous (f i a) ∧ HasCompactSupport (f i a)) :
    Nonnegative (∫ g, ∑ i, ∑ j,
      coeff π (u i) (u j) g * ∑ a, regCoeff dg (f i a) (f j a) g ∂dg) := by
  rw [regular_sum_gram_eq dg π hπ u f hf]
  simp_rw [← Complex.ofReal_pow,← Complex.ofReal_sum]
  exact ⟨Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _),rfl⟩

end BMSZ.Analysis.Positive
