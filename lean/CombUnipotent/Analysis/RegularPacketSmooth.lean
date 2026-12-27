import CombUnipotent.Analysis.RegularSmoothCoeff
import CombUnipotent.Analysis.RegularPacketProof
import CombUnipotent.Analysis.SphericalCost

/-! # Two-sided compact averaging commutes with forming finite regular packets -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {K : Subgroup G}
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

section
variable (dk : Measure K) [IsFiniteMeasure dk] (κ η : C(K,ℂ)) {f h : G → ℂ}

def kKernel (f : G → ℂ) (g : G) (p : K × K) : ℂ :=
  star (κ p.1) * η p.2 * f ((p.1 : G)⁻¹ * g * p.2)

theorem integrable_kKernel (hf : Continuous f) (g : G) :
    Integrable (kKernel κ η f g) (dk.prod dk) := by
  have : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have hc : Continuous (kKernel κ η f g) := by unfold kKernel; fun_prop
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem kAverage_prod (hf : Continuous f) (g : G) :
    kAverage dk κ η f g = ∫ p, kKernel κ η f g p ∂(dk.prod dk) :=
  (integral_prod _ (integrable_kKernel dk κ η hf g)).symm

theorem kAverage_sub (hf : Continuous f) (hh : Continuous h) (g : G) :
    kAverage dk κ η f g - kAverage dk κ η h g =
      kAverage dk κ η (fun x ↦ f x - h x) g := by
  rw [kAverage_prod dk κ η hf,kAverage_prod dk κ η hh,
    kAverage_prod dk κ η (f := fun x ↦ f x - h x) (hf.sub hh),← integral_sub
      (integrable_kKernel dk κ η hf g) (integrable_kKernel dk κ η hh g)]
  simp only [kKernel, mul_sub]

theorem kAverage_sum {ι : Type*} [Fintype ι] {f : ι → G → ℂ}
    (hf : ∀ i, Continuous (f i)) (g : G) :
    kAverage dk κ η (fun x ↦ ∑ i, f i x) g = ∑ i, kAverage dk κ η (f i) g := by
  rw [kAverage_prod dk κ η (continuous_finsetSum _ (fun i _ ↦ hf i))]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ ↦ (kAverage_prod dk κ η (hf i) g).symm)
  rw [← integral_finsetSum _ (fun i _ ↦ integrable_kKernel dk κ η (hf i) g)]
  simp only [kKernel, Finset.mul_sum]

end

namespace Packet
variable [T2Space G] [LocallyCompactSpace G] {r : ℕ} (R : Packet G r)
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  (dk : Measure K) [IsFiniteMeasure dk] (κ : Fin r → C(K,ℂ))

def smooth : Packet G r where
  n := R.n
  f a i := smoothK dk (κ i) (R.f a i)
  good a i := ⟨smoothK_continuous dk (κ i) (R.good a i).1,
    smoothK_compact dk (κ i) (R.good a i).2⟩

theorem entry_smooth (i j : Fin r) (g : G) :
    (R.smooth dk κ).entry dg i j g = kAverage dk (κ i) (κ j) (R.entry dg i j) g := by
  rw [show R.entry dg i j = fun t ↦ ∑ a, regCoeff dg (R.f a i) (R.f a j) t from rfl,
    kAverage_sum dk (κ i) (κ j) (f := fun a ↦ regCoeff dg (R.f a i) (R.f a j))
      (fun a ↦ regCoeff_continuous dg (R.good a i) (R.good a j))]
  exact Finset.sum_congr rfl fun a _ ↦ regCoeff_smoothK dg dk (κ i) (κ j)
    (R.good a i).1 (R.good a i).2 (R.good a j).1 (R.good a j).2 g

end Packet
end BMSZ.Analysis.Positive
