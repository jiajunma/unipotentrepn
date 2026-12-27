import CombUnipotent.Analysis.CHHIntegral
import CombUnipotent.Analysis.CHHSum
import CombUnipotent.Analysis.CHHHolderVector

/-! # Intertwining a compact test with integrated vectors -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {f : Fin r → G → ℂ}
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {τ : Action G Q} (hτ : ∀ z, Continuous fun g ↦ τ g z)

def column (dg : Measure G) (τ : Action G Q) (v : Q) (f : Fin r → G → ℂ) (i : Fin r) :=
  ∫ x, f i x • τ x v ∂dg

include hτ
theorem column_coeff (u v : Q) {k : G → ℂ} (hk : Continuous k ∧ HasCompactSupport k)
    (g : G) :
    (∫ x, coeff τ u v x * k (g⁻¹*x) ∂dg) = coeff τ u (∫ x, k x • τ x v ∂dg) g := by
  let A := (τ g).toContinuousLinearEquiv.toContinuousLinearMap
  have hi := chh_integrable dg hτ v hk
  have he : coeff τ u (∫ x, k x • τ x v ∂dg) g =
      ⟪u,A (∫ x, k x • τ x v ∂dg)⟫_ℂ := rfl
  rw [he,← A.integral_comp_comm hi,← integral_inner (A.integrable_comp hi)]
  rw [← integral_mul_left_eq_self (fun x ↦ coeff τ u v x * k (g⁻¹*x)) g]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,inner_smul_right,inv_mul_cancel_left,coeff,map_mul,mul_comm]
  rfl

theorem column_op (L : DualTest D r) (v : Q) (hf : Good f) (w : Fin r → Q) :
    dot w (column dg τ v (op L hf)) = L (matrix D τ hτ w (column dg τ v f)) := by
  rw [← pairing_op dg L hf (fun i ↦ coeff τ (w i) v)
    (fun i ↦ continuous_const.inner (hτ v)) _
    (fun i j g ↦ column_coeff dg hτ (w i) v (hf j) g)]
  apply Finset.sum_congr rfl
  intro i _
  have he := (column_coeff dg hτ (w i) v (op_good L hf i) 1).symm
  simp only [inv_one,one_mul,coeff,map_one] at he
  exact he

theorem column_shift (L : DualTest D r) (e : ℝ) (v : Q) (hf : Good f) (w : Fin r → Q) :
    dot w (column dg τ v (shift L e hf)) =
      L (matrix D τ hτ w (column dg τ v f)) + (e:ℂ) * dot w (column dg τ v f) := by
  have h (i : Fin r) : column dg τ v (shift L e hf) i =
      column dg τ v (op L hf) i + (e:ℂ) • column dg τ v f i := by
    simp only [column,shift,add_smul,mul_smul]
    have hi : Integrable (fun x ↦ (e:ℂ) • f i x • τ x v) dg :=
      (chh_integrable dg hτ v (hf i)).smul (e:ℂ)
    rw [integral_add (chh_integrable dg hτ v (op_good L hf i)) hi,integral_smul]
  rw [← column_op dg hτ L v hf]
  simp only [dot,h,inner_add_right,inner_smul_right, Finset.sum_add_distrib,Finset.mul_sum]

end BMSZ.Analysis.Positive.CHH
