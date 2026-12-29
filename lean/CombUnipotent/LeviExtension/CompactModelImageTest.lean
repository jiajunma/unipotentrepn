import CombUnipotent.LeviExtension.CompactModelSampling
import CombUnipotent.LeviExtension.CompactModelDetection

/-! # Membership in the compact image from scalarized averages -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical

variable {X H : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace H] [Group H]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]

variable {I A : Type} [AddCommGroup A] [Module ℂ A]

/-- Finite-dimensional separation, applied to the compact image.
The lift is tested only by scalar values of the original sections.
No vector-valued disintegration or uniform approximation is needed. -/
theorem image_of_scalar_tests (h : compactTests H) {q : X → H} (hq : IsProperMap q)
    (x₀ : X) (h₀ : q x₀ = 1) (P : Submodule ℂ A) [FiniteDimensional ℂ P]
    (L : I → A →ₗ[ℂ] ℂ) (hL : ∀ a, (∀ i, L i a = 0) → a = 0)
    {p : A} (f : X → A) (hc : ∀ i, Continuous fun x ↦ L i (f x))
    (he : ∀ x, q x = 1 → f x = p)
    (hb : ∀ b : testFunctions H, ∃ v ∈ P,
      ∀ i, L i v = ∫ x, b.val (q x) * L i (f x) ∂μ) :
    p ∈ P := by
  by_contra hn
  obtain ⟨J,hJ,s,u,hp,hz⟩ := finite_separation L hL P hn
  let c (x : X) := ∑ j, u j * L (s j) (f x)
  have ht : Continuous c :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (hc (s j))
  have ht₀ (x) (hx : q x = 1) : c x = 1 := by
    unfold c
    rw [he x hx,hp]
  obtain ⟨b,hd⟩ := scalar_detection (μ := μ) h hq x₀ h₀ ht ht₀
  obtain ⟨v,hv,hr⟩ := hb b
  let g (j : J) (x : X) := b.val (q x) * L (s j) (f x)
  have hi (j) : Integrable (g j) μ :=
    ((b.prop.2.continuous.comp hq.continuous).mul (hc (s j))).integrable_of_hasCompactSupport
      (chart_proper_test hq b.prop.1 _)
  have ha (x) : b.val (q x) * c x = ∑ j, u j * g j x := by
    unfold c g
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _
  apply hd
  simp_rw [ha]
  rw [chart_test_pairing μ g u hi]
  convert hz v hv using 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (u j * ·) (hr (s j)).symm

end BMSZ.Theory.LeviExtension
