import CombUnipotent.Analysis.CHHTranslate

/-! # Commuting a matrix functional with integration -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory Filter Topology
open scoped InnerProductSpace Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Set G} [CompactSpace D] {r : ℕ}
  {f : Fin r → G → ℂ}
  [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]

def evaluate (i j : Fin r) (g : D) : Test D r →L[ℂ] ℂ :=
  let p : Test D r →L[ℂ] (Fin r → C(D,ℂ)) := ContinuousLinearMap.proj i
  let q : (Fin r → C(D,ℂ)) →L[ℂ] C(D,ℂ) := ContinuousLinearMap.proj j
  (ContinuousMap.evalCLM ℂ g).comp (q.comp p)

theorem pairing_op (L : DualTest D r) (hf : Good f) (c : Fin r → G → ℂ)
    (hc : ∀ i, Continuous (c i)) (M : Test D r)
    (hM : ∀ i j (g : D), (∫ x, c i x * f j ((g:G)⁻¹*x) ∂dg) = M i j g) :
    (∑ i, ∫ x, c i x * op L hf i x ∂dg) = L M := by
  let F (i : Fin r) (x : G) := c i x • row D hf i x
  have hi (i : Fin r) : Integrable (F i) dg :=
    ((hc i).smul (row_continuous D hf i)).integrable_of_hasCompactSupport
      ((row_compact D hf i).smul_left (f := c i))
  have he (i : Fin r) : (∫ x, c i x * op L hf i x ∂dg) = L (∫ x, F i x ∂dg) := by
    rw [← L.integral_comp_comm (hi i)]
    simp only [F,op,map_smul,smul_eq_mul]
  simp only [he,← map_sum]
  congr 1
  ext i j g
  change evaluate i j g (∑ a, ∫ x, F a x ∂dg) = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [← (evaluate i j g).integral_comp_comm (hi i)]
    change (∫ x, (F i x) i j g ∂dg) = _
    simpa [F,row] using hM i j g
  · intro a _ h
    rw [← (evaluate i j g).integral_comp_comm (hi a)]
    change (∫ x, (F a x) i j g ∂dg) = _
    simp [F,row,Ne.symm h]
  · simp

theorem regular_op (L : DualTest D r) (hf : Good f) {w : Fin r → G → ℂ} (hw : Good w) :
    (∑ i, regCoeff dg (w i) (op L hf i) 1) = L (regular D dg hw hf) := by
  simpa only [regCoeff,inv_one,one_mul] using
    pairing_op dg L hf (fun i x ↦ star (w i x)) (fun i ↦ (hw i).1.star)
      (regular D dg hw hf) (fun _ _ _ ↦ rfl)

theorem regular_shift (L : DualTest D r) (e : ℝ) (hf : Good f)
    (w : Fin r → G → ℂ) (hw : Good w) :
    (∑ i, regCoeff dg (w i) (shift L e hf i) 1) =
      L (regular D dg hw hf) + (e:ℂ) * (∑ i, regCoeff dg (w i) (f i) 1) := by
  have h (i : Fin r) : regCoeff dg (w i) (shift L e hf i) 1 =
      regCoeff dg (w i) (op L hf i) 1 + (e:ℂ) * regCoeff dg (w i) (f i) 1 := by
    have hi {k : G → ℂ} (hk : Continuous k ∧ HasCompactSupport k) :
        Integrable (fun x ↦ star (w i x) * k x) dg :=
      ((hw i).1.star.mul hk.1).integrable_of_hasCompactSupport
        (hk.2.smul_left (f := fun x ↦ star (w i x)))
    simp only [regCoeff,inv_one,one_mul,shift,mul_add,mul_left_comm _ (e:ℂ)]
    rw [integral_add (hi (op_good L hf i)) ((hi (hf i)).const_mul _),integral_const_mul]
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum,regular_op dg L hf hw]

end BMSZ.Analysis.Positive.CHH
