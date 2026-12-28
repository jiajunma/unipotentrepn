import CombUnipotent.Theory.GoodIntegralHilbertFormula

/-! # Finite Gram identities for translated successive integrals -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
variable {T : Tower} {C : Charts T} {M : LiftPlan}
  {xs : DualPart} {s : Kind} {z : Signs} {a : T.A} {v : MarkedCycle}

variable {ι : Type} [Fintype ι]

theorem gram {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Positive.Action G H) (g : ι → G) (x : ι → H) (c : ι → ℂ) :
    (∑ i, ∑ j, conj (c i) * c j * coeff π (x i) (x j) ((g i)⁻¹ * g j)) =
      ((‖∑ i, c i • π (g i) (x i)‖ ^ 2 : ℝ) : ℂ) := by
  have hu (z : H) : ⟪z,z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
  rw [← hu,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left,inner_smul_right,← mul_assoc]
  have h : π (g i) (π ((g i)⁻¹ * g j) (x j)) = π (g j) (x j) := by
    change (π (g i) * π ((g i)⁻¹ * g j)) (x j) = _
    rw [← map_mul,mul_inv_cancel_left]
  rw [← h,(π (g i)).inner_map_map]
  rfl

namespace Representative
variable (R : Representative M C xs s z a v) (g : ι → (M.obj R.p).G)
  (x : ι → (M.rep R.p).E) (c : ι → ℂ) (f : ι → ι → (M.obj R.p).G → ℂ)

def sum := ∑ i, c i • R.unitaryAction (g i) (R.embed (R.transport.i (x i)))

def value := ∑ i, ∑ j, conj (c i) * c j *
  ((M.obj R.p).det ((g i)⁻¹ * g j) ^ R.e.val * f i j ((g i)⁻¹ * g j))

variable (hf : ∀ i j, Expansion M R.p (x i) (x j) (f i j))
include hf

theorem gram : R.value g c f = ((‖R.sum g x c‖ ^ 2 : ℝ) : ℂ) := by
  let w i := R.embed (R.transport.i (x i))
  unfold sum value
  rw [← GoodIntegral.gram R.unitaryAction g w c]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [w]
  rw [R.completed,R.matrix,(hf i j).sound.2.2]

theorem gram_nonnegative : 0 ≤ (R.value g c f).re := by
  rw [R.gram g x c f hf,Complex.ofReal_re]
  exact sq_nonneg _

theorem gram_strict : 0 < (R.value g c f).re ↔ R.sum g x c ≠ 0 := by
  rw [R.gram g x c f hf,Complex.ofReal_re,sq_pos_iff,norm_ne_zero_iff]

end Representative

end BMSZ.Theory.GoodIntegral
