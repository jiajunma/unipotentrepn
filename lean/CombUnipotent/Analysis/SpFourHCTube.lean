import CombUnipotent.Analysis.SpFourHCProfile

/-! # The tube for the single real equation of a Hermitian null row -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real MeasureTheory Set WallHC
open QFour (cross cross_cont E spaceForm energy)

def swap : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.ofContinuousLinearMap Jmap.toContinuousLinearMap Jmap.toContinuousLinearMap
    (ContinuousLinearMap.ext JJ) (ContinuousLinearMap.ext JJ)

open Doubled in
theorem full_volume (g : G) : MeasurePreserving (act g) := by
    have h : MeasurePreserving (realizeLinear (act g)) := by
      apply Heisenberg.volume_form _ (realizeLinear swap)
      intro x y
      obtain ⟨p,rfl⟩ := pack.surjective x
      obtain ⟨q,rfl⟩ := pack.surjective y
      simp only [linear_pack,pack_dot]
      exact preserves g p q
    have he : ⇑(act g) = pack.symm ∘ realizeLinear (act g) ∘ pack := by
      funext x
      simp only [Function.comp_apply,linear_pack,ContinuousLinearEquiv.symm_apply_apply]
    rw [he]
    exact (pack_vol.symm pack.toHomeomorph.toMeasurableEquiv).comp (h.comp pack_vol)

def dev (q : Quat) := |q.1.re|

theorem dev_cont : Continuous dev := by unfold dev; fun_prop

def tube (ε : ℝ) : Set Space := {x | dot x x ≤ 1 ∧ dev (cross x) ≤ ε}

theorem tube_compact (ε : ℝ) : IsCompact (tube ε) := by
  have h : IsClosed (tube ε) := (isClosed_le datum.energy_cont continuous_const).inter
    (isClosed_le (dev_cont.comp cross_cont) continuous_const)
  refine (isCompact_closedBall (0:Space) 1).of_isClosed_subset h ?_
  intro x hx
  have he := hx.1
  rw [dot,QFour.energy] at he
  rw [Metric.mem_closedBall,dist_zero_right]
  simp only [Prod.norm_def,max_le_iff]
  have ha := sq_nonneg ‖x.1.1‖
  have hb := sq_nonneg ‖x.1.2‖
  have hc := sq_nonneg ‖x.2.1‖
  have hd := sq_nonneg ‖x.2.2‖
  exact ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith,by nlinarith⟩

theorem dot_J (x : Space) : datum.dot x (J x) = 2 * (cross x).1.re := by
  rw [← show (form x (J x)).1.re = datum.dot x (J x) from spaceForm.re _ _,cross_J]
  simp [adj,two_mul]

theorem tube_compact_preimage (k : K) (ε : ℝ) :
    act k.val ⁻¹' tube ε = tube ε := by
  ext x
  have he : datum.dot (act k.val x) (J (act k.val x)) = datum.dot x (J x) :=
    preserves k.val x x
  rw [dot_J,dot_J] at he
  have hd := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he
  simp only [tube,mem_preimage,mem_ofPred_eq,dot_compact,dev,hd]

theorem tube_volume (k : K) (ε : ℝ) :
    MeasurePreserving (act k.val) (volume.restrict (tube ε)) (volume.restrict (tube ε)) := by
  have h := (full_volume k.val).restrict_preimage (tube_compact ε).measurableSet
  rwa [tube_compact_preimage] at h

theorem tube_zero {x : Space} (h : x ∈ tube 0) :
    ∃ (c : ℝ) (k : K), 0 ≤ c ∧ c ≤ 1 ∧ x = c • act k.val E := by
  by_cases he : x = 0
  · exact ⟨0,1,le_rfl,zero_le_one,by rw [zero_smul,he]⟩
  have hp := datum.pos x he
  have hs : datum.dot ((√(datum.dot x x))⁻¹ • x) ((√(datum.dot x x))⁻¹ • x) = 1 :=
    datum.normalize he
  have hn : datum.dot E (J E) = 0 := by
    rw [dot_J]
    simp [E,QFour.fstVec,cross,QMat.mul_zero]
  have hz (c : ℝ) : datum.dot (c • x) (J (c • x)) = 0 := by
    change datum.dot _ (Jmap _) = 0
    rw [map_smul,map_smul,map_smul,LinearMap.smul_apply]
    change c * (c * datum.dot x (J x)) = 0
    rw [dot_J,abs_nonpos_iff.mp h.2,mul_zero,mul_zero,mul_zero]
  obtain ⟨k,hk⟩ := transitive _ _ dot_E hs hn (hz _)
  refine ⟨_,k,sqrt_nonneg (datum.dot x x),sqrt_le_one.mpr h.1,?_⟩
  rw [hk,smul_smul,mul_inv_cancel₀ (sqrt_pos_of_pos hp).ne',one_smul]

theorem kernel_radial (t c : ℝ) (h : 0 ≤ c) (h' : c ≤ 1) (x : Space) :
    kernel t x ≤ kernel t (c • x) := by
  have hs : shape (c • x) = c^2 * shape x := by
    have hh : cross (c • x) = c^2 • cross x := by
      simp only [cross,Prod.smul_fst,Prod.smul_snd,map_smul,adj_smul,mul_smul_left,
        mul_smul_right,smul_smul,← sq,← smul_add]
    rw [shape,shape,hh,size_smul,sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _)]
  have hp := shift_pos t
  have he : c^2 ≤ 1 := by nlinarith
  have hn : 0 ≤ shape x := sqrt_nonneg _
  rw [kernel,kernel,hs,Prod.smul_fst,Prod.smul_fst,norm_smul,Real.norm_of_nonneg h,mul_pow]
  rw [inv_eq_one_div,inv_eq_one_div]
  apply one_div_le_one_div_of_le <;> try positivity
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_of_le_one_left (sq_nonneg _) he) le_rfl) 2)
    (pow_le_pow_left₀ (by positivity)
      (add_le_add (mul_le_of_le_one_left hn he) le_rfl) 3) (by positivity) (by positivity)

end BMSZ.Analysis.Principal.Model.SpFour
