import CombUnipotent.Analysis.QuaternionFourHCWeight
import CombUnipotent.Analysis.QuaternionDoubledRight

/-! # Compact orbits and invariant tubes in the real sixteen-space -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour
open Witt Real MeasureTheory Set WallHC
open QMat (pack)

def dev (q : Quat) : ℝ := max |q.1.im| (max |q.2.re| |q.2.im|)

theorem dev_nonneg (q : Quat) : 0 ≤ dev q :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem dev_eq (p q : Quat) (h : p - adj p = q - adj q) : dev p = dev q := by
  have h₁ := congrArg (fun a : Quat ↦ a.1.im) h
  have h₂ := congrArg (fun a : Quat ↦ a.2.re) h
  have h₃ := congrArg (fun a : Quat ↦ a.2.im) h
  simp [adj] at h₁ h₂ h₃
  rw [dev,dev,show p.1.im = q.1.im by linarith, show p.2.re = q.2.re by linarith,
    show p.2.im = q.2.im by linarith]

theorem dev_zero {p : Quat} (h : dev p ≤ 0) : p = adj p := by
  simp only [dev,max_le_iff,abs_nonpos_iff] at h
  exact Prod.ext (Complex.ext (by simp [adj]) (by simp [adj,h.1]))
    (Complex.ext (by simp [adj,h.2.1]) (by simp [adj,h.2.2]))

theorem cross_cont : Continuous cross := by unfold cross mul adj; fun_prop
theorem dev_cont : Continuous dev := by unfold dev; fun_prop

def tube (ε : ℝ) : Set Space := {x | dot x x ≤ 1 ∧ dev (cross x) ≤ ε}

theorem tube_compact (ε : ℝ) : IsCompact (tube ε) := by
  have h : IsClosed (tube ε) := (isClosed_le datum.energy_cont continuous_const).inter
    (isClosed_le (dev_cont.comp cross_cont) continuous_const)
  refine (isCompact_closedBall (0:Space) 1).of_isClosed_subset h ?_
  intro x hx
  have he := hx.1
  rw [energy] at he
  rw [Metric.mem_closedBall,dist_zero_right]
  simp only [Prod.norm_def,max_le_iff]
  have ha := sq_nonneg ‖x.1.1‖
  have hb := sq_nonneg ‖x.1.2‖
  have hc := sq_nonneg ‖x.2.1‖
  have hd := sq_nonneg ‖x.2.2‖
  exact ⟨⟨by nlinarith,by nlinarith⟩,by nlinarith,by nlinarith⟩

theorem tube_compact_preimage (k : K) (ε : ℝ) :
    act k.val ⁻¹' tube ε = tube ε := by
  ext x
  have he : form (act k.val x) (J (act k.val x)) = form x (J x) :=
    spaceForm.invariance k.val x x
  rw [cross_J,cross_J] at he
  simp only [tube,mem_preimage,mem_ofPred_eq,dot_compact,dev_eq _ _ he]

theorem tube_volume (k : K) (ε : ℝ) :
    MeasurePreserving (act k.val) (volume.restrict (tube ε)) (volume.restrict (tube ε)) := by
  have h := (Doubled.full_volume k.val).restrict_preimage (tube_compact ε).measurableSet
  rwa [tube_compact_preimage] at h

theorem dev_null {x : Space} (hx : dev (cross x) ≤ 0) : spaceForm.h x (datum.J x) = 0 := by
  change form x (J x) = 0
  rw [cross_J,sub_eq_zero]
  exact dev_zero hx

theorem tube_zero {x : Space} (h : x ∈ tube 0) :
    ∃ (c : ℝ) (k : K), 0 ≤ c ∧ c ≤ 1 ∧ x = c • act k.val E := by
  by_cases he : x = 0
  · exact ⟨0,1,le_rfl,zero_le_one,by rw [zero_smul,he]⟩
  have hp := datum.pos x he
  have hs : datum.dot ((√(datum.dot x x))⁻¹ • x) ((√(datum.dot x x))⁻¹ • x) = 1 :=
    datum.normalize he
  obtain ⟨k,hk⟩ := spaceForm.transitive _ _ dot_E hs null_E
    (spaceForm.scale_null x (dev_null h.2) _)
  refine ⟨_,k,sqrt_nonneg (datum.dot x x),sqrt_le_one.mpr h.1,?_⟩
  change x = √(datum.dot x x) • k.val E
  rw [hk,smul_smul,mul_inv_cancel₀ (sqrt_pos_of_pos hp).ne',one_smul]

theorem kernel_radial (t c : ℝ) (h : 0 ≤ c) (h' : c ≤ 1) (x : Space) :
    kernel t x ≤ kernel t (c • x) := by
  have hs : scalar (c • x) = c^2 * scalar x := by
    simp only [scalar,cross,Prod.smul_fst,Prod.smul_snd,map_smul,adj_smul,mul_smul_left,
      mul_smul_right,smul_smul,← sq,← smul_add]
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Prod.fst_add,Complex.add_re]
  have hp := shift_pos t
  have he : c^2 ≤ 1 := by nlinarith
  rw [kernel,kernel,hs,Prod.smul_fst,Prod.smul_fst,abs_mul,abs_of_nonneg (sq_nonneg c),
    norm_smul,Real.norm_of_nonneg h,mul_pow]
  rw [inv_eq_one_div,inv_eq_one_div]
  apply one_div_le_one_div_of_le <;> try positivity
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_of_le_one_left (sq_nonneg _) he) le_rfl) 2)
    (add_le_add (mul_le_of_le_one_left (abs_nonneg _) he) le_rfl) (by positivity) (by positivity)

end BMSZ.Analysis.Principal.Model.QFour
