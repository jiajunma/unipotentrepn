import CombUnipotent.Analysis.RegularPacket
import CombUnipotent.Analysis.RegularGramSum

/-! # Energy and positivity of a finite regular packet -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

theorem energy_eq_regCoeff {G : Type*} [Group G] [MeasurableSpace G]
    (dg : Measure G) (f : G → ℂ) : (energy dg f : ℂ) = regCoeff dg f f 1 := by
  rw [energy,regCoeff,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [inv_one,one_mul]
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]
  rfl

namespace Packet
variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] {r : ℕ}
  (R : Packet G r) (dg : Measure G)

theorem energy_nonneg (i : Fin r) : 0 ≤ R.energy dg i :=
  Finset.sum_nonneg fun _ _ ↦ BMSZ.Analysis.Positive.energy_nonneg _ _

theorem energy_eq [Group G] (i : Fin r) : (R.energy dg i : ℂ) = R.entry dg i i 1 := by
  simp only [energy,Complex.ofReal_sum,energy_eq_regCoeff,entry]

variable [Group G] [IsTopologicalGroup G] [BorelSpace G] [dg.IsHaarMeasure]

theorem entry_continuous (i j : Fin r) : Continuous (R.entry dg i j) :=
  regCoeff_sum_continuous dg (f := fun a ↦ R.f a i) (h := fun a ↦ R.f a j)
    (fun a ↦ R.good a i) (fun a ↦ R.good a j)

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  (π : Action G P) (hπ : ∀ z, Continuous (fun g ↦ π g z))
include hπ

theorem integrable (u v : P) (i j : Fin r) :
    Integrable (fun g ↦ coeff π u v g * R.entry dg i j g) dg :=
  regular_sum_integrable dg π hπ u v (f := fun a ↦ R.f a i) (h := fun a ↦ R.f a j)
    (fun a ↦ R.good a i) (fun a ↦ R.good a j)

variable [CompleteSpace P] [LocallyCompactSpace G] [SecondCountableTopology G]
  [dg.IsInvInvariant]

theorem gram_eq (u : Fin r → P) :
    (∫ g, ∑ i, ∑ j, coeff π (u i) (u j) g * R.entry dg i j g ∂dg) =
      ∑ a, ((‖∑ i, ∫ x, R.f a i x • π x⁻¹ (u i) ∂dg‖ : ℂ) ^ 2) :=
  regular_sum_gram_eq dg π hπ u (fun i a ↦ R.f a i) (fun i a ↦ R.good a i)

theorem gram (u : Fin r → P) :
    Nonnegative (∫ g, ∑ i, ∑ j, coeff π (u i) (u j) g * R.entry dg i j g ∂dg) :=
  regular_sum_gram dg π hπ u (fun i a ↦ R.f a i) (fun i a ↦ R.good a i)

end Packet
end BMSZ.Analysis.Positive
