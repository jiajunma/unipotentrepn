import CombUnipotent.Howe.MatrixTests
import CombUnipotent.Howe.TestIntegral
import CombUnipotent.Analysis.TensorTransport
import CombUnipotent.Analysis.OpenCellFrechetBilinear

/-!
# Averaging two translated vectors against matrix tests

For a continuous bilinear pairing the two inverse translates
have polynomial growth, uniformly on seminorm balls. The Schwartz
test absorbs both exponents and one integrable inverse power.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
open Symplectic.RadialGrowth NativeCoordinates RallisRange.SourceNorms
open OpenCell.Induction OpenCell.Frechet MeasureTheory

variable {A : ClassicalGroup} {E F : Type}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}
    (a : SmoothModerate A π) (b : SmoothModerate A σ)
    {J : Pairing E F} (hc : Continuous fun z : E × F ↦ J z.1 z.2)

include a in
theorem inverse_height (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ (n : ℕ) (q : Seminorm ℂ E), Continuous q ∧
      ∀ g : A.G, ∀ x, p (π g⁻¹ x) ≤ q x * height (matrixAction A) g ^ n := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have hu : Uniform (weight A.native.coord) (fun g : A.G ↦ π g⁻¹) := by
    intro r hr
    obtain ⟨k,t,ht,h⟩ := a.growth r hr
    refine ⟨k,t,ht,fun g x ↦ ?_⟩
    have hh := h g⁻¹ x
    rw [Symplectic.RadialGrowth.weight,A.mass_inverse] at hh
    exact hh
  exact in_matrix (standard A) hu p hp

include a b hc

theorem orbital_bound :
    ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F) (r : Seminorm ℂ (Tests A)),
      Continuous p ∧ Continuous q ∧ Continuous r ∧
      ∀ (g : A.G) (x : E) (y : F) (f : Tests A),
        ‖J (π g⁻¹ x) (σ g⁻¹ y) * f (matrixAction A g)‖ ≤
          (height (matrixAction A) g ^ (matrixWeight A).power)⁻¹ * p x * (q y * r f) := by
  have := a.poly
  have := b.poly
  obtain ⟨u,v,hu,hv,h⟩ := pairing_seminorms hc
  obtain ⟨i,p,hp,hi⟩ := inverse_height a u hu
  obtain ⟨j,q,hq,hj⟩ := inverse_height b v hv
  let n := (matrixWeight A).power
  obtain ⟨r,hr,hk⟩ := evaluation_bound A (n+i+j)
  refine ⟨p,q,r,hp,hq,hr,fun g x y f ↦ ?_⟩
  let w := height (matrixAction A) g
  have hw : 0 < w := height_pos _ _
  have he := (h (π g⁻¹ x) (σ g⁻¹ y)).trans
    (mul_le_mul (hi g x) (hj g y) (apply_nonneg _ _)
      (mul_nonneg (apply_nonneg _ _) (pow_nonneg hw.le _)))
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans ?_
  change p x * w ^ i * (q y * w ^ j) * ‖f (matrixAction A g)‖ ≤ (w ^ n)⁻¹ * p x * (q y * r f)
  rw [mul_assoc ((w ^ n)⁻¹),le_inv_mul_iff₀ (pow_pos hw n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hk g f) (apply_nonneg q y)) (apply_nonneg p x))
  change _ ≤ p x * (q y * (w ^ (n+i+j) * ‖f (matrixAction A g)‖))
  rw [pow_add,pow_add]
  exact le_of_eq (by ring)

theorem orbital_pair :
    ∃ B : Pairing E (CompletedTensor F (Tests A)),
      (Continuous fun z : E × CompletedTensor F (Tests A) ↦ B z.1 z.2) ∧
      ∀ x y (f : Tests A),
        Integrable (fun g ↦ J (π g⁻¹ x) (σ g⁻¹ y) * f (matrixAction A g)) A.dg ∧
        B x (pureTensor y f) = ∫ g, J (π g⁻¹ x) (σ g⁻¹ y) * f (matrixAction A g) ∂A.dg := by
  obtain ⟨p,q,r,hp,hq,hr,hb⟩ := orbital_bound a b hc
  let T (g : A.G) := J.pull (π g⁻¹) (σ g⁻¹)
  let L (g : A.G) := (OpenCell.Kernel.point (matrixAction A g)).toLinearMap
  refine BMSZ.Howe.test_integral T L hp hq hr (fun g ↦
    inv_nonneg.mpr (pow_nonneg (height_pos _ g).le _)) (matrixWeight A).integral hb ?_
  intro x y f
  exact ((hc.comp (((a.strong x).comp continuous_inv).prodMk
    ((b.strong y).comp continuous_inv))).mul
      (f.continuous.comp (matrix_cont A))).aestronglyMeasurable

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
