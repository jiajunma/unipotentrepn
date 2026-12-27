import CombUnipotent.Analysis.PrincipalWittBoundary

/-!
# Two by two quaternionic matrices in the two doubled-root examples
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt

abbrev Mat := (Quat × Quat) × (Quat × Quat)
def unit : Mat := ((e,0),(0,e))
def prod (A B : Mat) : Mat :=
  ((mul A.1.1 B.1.1 + mul A.1.2 B.2.1,mul A.1.1 B.1.2 + mul A.1.2 B.2.2),
    (mul A.2.1 B.1.1 + mul A.2.2 B.2.1,mul A.2.1 B.1.2 + mul A.2.2 B.2.2))

def starM (A : Mat) : Mat :=
  ((adj A.1.1,adj A.2.1),(adj A.1.2,adj A.2.2))

def congruence (A Q : Mat) := prod (prod A Q) (starM A)

theorem mul_zero (x : Quat) : mul x 0 = 0 := by simp [mul]
theorem zero_mul (x : Quat) : mul 0 x = 0 := by simp [mul]
theorem e_mul (x : Quat) : mul e x = x := by simp [mul,e]
theorem adj_adj (x : Quat) : adj (adj x) = x := by simp [adj]
theorem adj_e : adj e = e := by simp [adj,e]
theorem adj_zero : adj 0 = 0 := by simp [adj]
theorem adj_center (x : ℝ) : adj (center x) = center x := by simp [adj,center]
theorem center_eq (x : ℝ) : center x = x • e := by simp [center,e,Complex.real_smul]
theorem center_mul (x : ℝ) (q : Quat) : mul (center x) q = x • q := by
  rw [center_eq,mul_smul_left,e_mul]
theorem mul_center (x : ℝ) (q : Quat) : mul q (center x) = x • q := by
  rw [center_eq,mul_smul_right,mul_e]

theorem mul_adj (x : Quat) : mul x (adj x) = center (size x) := by
  rw [center,← det_eq]
  simp [mul,adj,det,mul_comm]

theorem adj_self_mul (x : Quat) : mul (adj x) x = center (size x) := by
  simpa only [adj_adj,size_adj] using mul_adj (adj x)

theorem self_adj {x : Quat} (hx : adj x = x) : center x.1.re = x := by
  have h := congrArg (fun y : Quat ↦ y.1.im) hx
  have h' := congrArg Prod.snd hx
  simp [adj] at h h'
  apply Prod.ext
  · apply Complex.ext <;> simp [center]
    linarith
  · exact (neg_eq_self.mp h').symm

theorem prod_assoc (A B C : Mat) : prod (prod A B) C = prod A (prod B C) := by
  simp only [prod,mul_add_left,mul_add_right,mul_assoc']
  apply Prod.ext <;> apply Prod.ext <;> dsimp <;> abel

theorem prod_unit (A : Mat) : prod A unit = A := by
  simp [prod,unit,mul_zero,mul_e]

theorem unit_prod (A : Mat) : prod unit A = A := by
  simp [prod,unit,zero_mul,e_mul]

theorem star_prod (A B : Mat) : starM (prod A B) = prod (starM B) (starM A) := by
  simp only [starM,prod,adj_add,adj_mul]

theorem star_star (A : Mat) : starM (starM A) = A := by simp [starM,adj_adj]

theorem prod_add_left (A B C : Mat) : prod (A+B) C = prod A C + prod B C := by
  simp only [prod,Prod.fst_add,Prod.snd_add,mul_add_left]
  apply Prod.ext <;> apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

theorem prod_add_right (A B C : Mat) : prod A (B+C) = prod A B + prod A C := by
  simp only [prod,Prod.fst_add,Prod.snd_add,mul_add_right]
  apply Prod.ext <;> apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> abel

theorem prod_smul_left (c : ℝ) (A B : Mat) : prod (c • A) B = c • prod A B := by
  simp only [prod,Prod.smul_fst,Prod.smul_snd,mul_smul_left,← smul_add,Prod.smul_mk]

theorem prod_smul_right (c : ℝ) (A B : Mat) : prod A (c • B) = c • prod A B := by
  simp only [prod,Prod.smul_fst,Prod.smul_snd,mul_smul_right,← smul_add,Prod.smul_mk]

theorem congr_add (A Q R : Mat) :
    congruence A (Q+R) = congruence A Q + congruence A R := by
  rw [congruence,prod_add_right,prod_add_left]
  rfl

theorem congr_smul (a : ℝ) (A Q : Mat) :
    congruence A (a • Q) = a • congruence A Q := by
  rw [congruence,prod_smul_right,prod_smul_left]
  rfl

theorem congr_unit (Q : Mat) : congruence unit Q = Q := by
  have h : starM unit = unit := by simp [starM,unit,adj_e,adj_zero]
  rw [congruence,h,unit_prod,prod_unit]

theorem congr_prod (A B Q : Mat) :
    congruence (prod A B) Q = congruence A (congruence B Q) := by
  simp only [congruence,star_prod,prod_assoc]

theorem congr_self (A Q : Mat) (hq : starM Q = Q) :
    starM (congruence A Q) = congruence A Q := by
  rw [congruence,star_prod,star_star,star_prod,hq,prod_assoc]

theorem congr_cont : Continuous (fun A : Mat ↦ congruence A unit) := by
  rw [show (fun A : Mat ↦ congruence A unit) = (fun A ↦ prod A (starM A)) by
    funext A; rw [congruence,prod_unit]]
  unfold prod starM adj mul
  fun_prop

end BMSZ.Analysis.Principal.Model.QMat
