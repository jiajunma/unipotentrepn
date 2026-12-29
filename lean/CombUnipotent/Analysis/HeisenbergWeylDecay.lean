import CombUnipotent.Analysis.HeisenbergWeylPaths
import Mathlib.Analysis.LocallyConvex.Barrelled

/-!
# Rapid decay of the extended coefficients

The common polynomial order stays fixed through all differentiations.
Summing the commutator bounds over an orthonormal basis adds one weight
at each step. Uniform boundedness yields continuous seminorms.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Weyl
open Heisenberg.Fourier Kernel Real Filter
open OpenCell.Kernel (wt wt_one wt_pos)
open scoped SchwartzMap NNReal InnerProductSpace

variable {l : ℕ}

/-- A finite set of frequencies controls the norm, also on the zero plane. -/
theorem frequency_bound (x : Plane l) :
    2 * π * ‖x‖ ≤ ∑ j, ‖frequency x (stdOrthonormalBasis ℝ (HilbertPlane l) j)‖ := by
  let b := stdOrthonormalBasis ℝ (HilbertPlane l)
  let z := WithLp.toLp 2 x
  have hz : ‖x‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact max_le (WithLp.norm_fst_le _ z) (WithLp.norm_snd_le _ z)
  have hb := norm_sum_le (Finset.univ) (fun i ↦ (b.repr z) i • b i)
  rw [b.sum_repr] at hb
  refine (mul_le_mul_of_nonneg_left (hz.trans hb) (by positivity : 0 ≤ 2 * π)).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change 2 * π * ‖(b.repr z) i • b i‖ = ‖frequency x (b i)‖
  rw [norm_smul,b.orthonormal.1 i,mul_one,b.repr_apply_apply,real_inner_comm z]
  unfold frequency
  rw [norm_mul,norm_neg,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  simp [z]

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [T2Space F] {P : Point l →* (F ≃L[ℂ] F)}

namespace Comparison
variable (R : Comparison P)

theorem frequency_step (w : HilbertPlane l) :
    ∃ (D : F →L[ℂ] F) (B : Model l →L[ℂ] Model l),
      ∀ g x v, ‖frequency x w‖ * ‖R.coefficient g x v‖ ≤
        ‖R.coefficient g x (D v)‖ + ‖R.coefficient (B g) x v‖ := by
  obtain ⟨D,B,he⟩ := R.commutator w
  refine ⟨D,B,fun g x v ↦ ?_⟩
  have hh := (eq_sub_of_add_eq (he g x v).symm)
  have ht := (congrArg norm hh).trans_le (norm_sub_le _ _)
  have hc (z : ℂ) : ‖Complex.conjCLE z‖ = ‖z‖ := Complex.norm_conj _
  rw [norm_mul,hc,hc,hc] at ht
  exact ht

theorem rapid (n : ℕ) (g : Model l) (v : F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, wt x ^ n * ‖R.coefficient g x v‖ ≤ C := by
  obtain ⟨k,hk⟩ := R.uniform_order
  have hm (m : ℕ) (f : Model l) (u : F) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, wt x ^ m * ‖R.coefficient f x u‖ ≤ C * wt x ^ k := by
    induction m generalizing f u with
    | zero => simpa only [pow_zero,one_mul] using hk f u
    | succ m ih =>
      obtain ⟨C,hC,hc⟩ := ih f u
      have hh (w : HilbertPlane l) :
          ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖frequency x w‖ * (wt x ^ m * ‖R.coefficient f x u‖) ≤
            B * wt x ^ k := by
        obtain ⟨D,B,hs⟩ := R.frequency_step w
        obtain ⟨M,hM,hm⟩ := ih f (D u)
        obtain ⟨N,hN,hn⟩ := ih (B f) u
        refine ⟨M+N,add_nonneg hM hN,fun x ↦ ?_⟩
        rw [mul_left_comm,add_mul]
        refine (mul_le_mul_of_nonneg_left (hs f x u) (pow_nonneg (wt_pos x).le m)).trans ?_
        rw [mul_add]
        exact add_le_add (hm x) (hn x)
      let b := stdOrthonormalBasis ℝ (HilbertPlane l)
      choose B hB hb using fun i ↦ hh (b i)
      refine ⟨C + (∑ i, B i) / (2*π),add_nonneg hC
        (div_nonneg (Finset.sum_nonneg fun i _ ↦ hB i) (by positivity)),fun x ↦ ?_⟩
      have hx := mul_le_mul_of_nonneg_right (frequency_bound x)
        (mul_nonneg (pow_nonneg (wt_pos x).le m) (norm_nonneg (R.coefficient f x u)))
      rw [Finset.sum_mul] at hx
      have hi := hx.trans (Finset.sum_le_sum fun i _ ↦ hb i x)
      rw [← Finset.sum_mul,mul_assoc] at hi
      rw [pow_succ',mul_assoc,add_mul]
      change (1+‖x‖) * _ ≤ _
      rw [add_mul,one_mul,div_mul_eq_mul_div]
      exact add_le_add (hc x) ((le_div_iff₀' (by positivity : 0 < 2*π)).mpr hi)
  obtain ⟨C,hC,he⟩ := hm (n+k) g v
  refine ⟨C,hC,fun x ↦ ?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos (wt_pos x) k)
  rw [mul_right_comm,← pow_add]
  exact he x

theorem rapid_seminorm (n : ℕ) (g : Model l) :
    ∃ p : Seminorm ℂ F, Continuous p ∧ ∀ x v, wt x ^ n * ‖R.coefficient g x v‖ ≤ p v := by
  let A (x : Plane l) : Seminorm ℂ F :=
    (normSeminorm ℂ ℂ).comp (((wt x ^ n : ℝ) : ℂ) • (R.coefficient g x).toLinearMap)
  have he (x : Plane l) (v : F) : A x v = wt x ^ n * ‖R.coefficient g x v‖ := by
    change ‖((wt x ^ n : ℝ) : ℂ) • R.coefficient g x v‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (wt_pos _).le _)]
  have hb : BddAbove (Set.range A) := by
    rw [Seminorm.bddAbove_range_iff]
    intro v
    obtain ⟨C,_,hC⟩ := R.rapid n g v
    exact ⟨C,by rintro _ ⟨x,rfl⟩; exact (he x v).trans_le (hC x)⟩
  have hc (x) : Continuous (A x) := by
    rw [funext (he x)]
    exact continuous_const.mul (R.coefficient g x).continuous.norm
  refine ⟨⨆ x, A x,?_,fun x v ↦ (he x v).symm.trans_le ((le_ciSup hb x) v)⟩
  have : (uniformity F).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace F := UniformSpace.pseudoMetricSpace _
  rw [Seminorm.coe_iSup_eq hb]
  exact Seminorm.continuous_iSup A hc hb

end Comparison
end BMSZ.Analysis.Heisenberg.Weyl
