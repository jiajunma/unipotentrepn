import CombUnipotent.Howe.HilbertBound
import CombUnipotent.Analysis.TensorAssocGauge

/-!
# Wave packet bounds on a finite tensor

At each packet coordinate choose a functional norming the contraction.
Linearity of the wave packet transform turns the required estimate
into the scalar envelope for a single Schwartz vector.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter OpenCell.Kernel OpenCell.Frechet FourierTransform
open scoped SchwartzMap InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def amplitudeLinear (g : 𝓢(V,ℂ)) (z : V × V) : 𝓢(V,ℂ) →ₗ[ℂ] ℂ where
  toFun f := amplitude g f z
  map_add' u v := by
    have hw : window g (u+v) z.1 = window g u z.1 + window g v z.1 := by
      ext; simp [add_mul]
    simp only [amplitude,hw,FourierTransform.fourier_add,add_apply]
  map_smul' c u := by
    have hw : window g (c • u) z.1 = c • window g u z.1 := by
      ext; simp [mul_assoc]
    simp only [amplitude,hw,FourierTransform.fourier_smul,smul_apply,RingHom.id_apply]

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [PolynormableSpace ℂ X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {n : ℕ} (g : 𝓢(V,ℂ)) (f : Fin n → 𝓢(V,ℂ)) (x : Fin n → X)

theorem polar_packet (p : Seminorm ℂ X) (hp : Continuous p) (z : V × V) :
    ∃ D : X →L[ℂ] ℂ, (∀ u, ‖D u‖ ≤ p u) ∧
      ‖amplitude g (∑ i, D (x i) • f i) z‖ = p (∑ i, amplitude g (f i) z • x i) := by
  obtain ⟨D,hd,he⟩ := norming hp (∑ i, amplitude g (f i) z • x i)
  refine ⟨D,hd,?_⟩
  rw [← he]
  change ‖amplitudeLinear g z (∑ i, D (x i) • f i)‖ = ‖D (∑ i, amplitudeLinear g z (f i) • x i)‖
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem packet_pure (L : CompletedTensor Y X →L[ℂ] ℂ)
    (p : Seminorm ℂ X) (hp : Continuous p) (u : Seminorm ℂ Y)
    (hl : ∀ y v, ‖L (pureTensor y v)‖ ≤ u y * p v) (z : V × V) (y : Y)
    {c : ℝ} (hc : ∀ D : X →L[ℂ] ℂ, (∀ v, ‖D v‖ ≤ p v) →
      u (amplitude g (∑ i, D (x i) • f i) z • y) ≤ c) :
    ‖∑ i, amplitude g (f i) z * L (pureTensor y (x i))‖ ≤ c := by
  let t := ∑ i, amplitude g (f i) z • x i
  have he : L (pureTensor y t) = ∑ i, amplitude g (f i) z * L (pureTensor y (x i)) := by
    change L (CompletedTensor.pure y t) =
      ∑ i, amplitude g (f i) z * L (CompletedTensor.pure y (x i))
    simp only [t,map_sum,map_smul,smul_eq_mul]
  obtain ⟨D,hd,hD⟩ := polar_packet g f x p hp z
  rw [← he]
  apply (hl y t).trans
  have h := hc D hd
  rw [map_smul_eq_mul,hD,mul_comm] at h
  exact h

end BMSZ.Analysis.Heisenberg.Kernel
