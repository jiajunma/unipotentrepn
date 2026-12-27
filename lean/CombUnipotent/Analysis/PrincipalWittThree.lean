import CombUnipotent.Analysis.PrincipalWittSingular
import CombUnipotent.Analysis.QuaternionFourUnitary

/-! # The skew-Hermitian space of quaternionic dimension three -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three
open Real
open QMat (zero_mul mul_zero e_mul adj_e adj_zero adj_adj adj_self_mul)

def h (x y : Space) : Quat :=
  mul (adj x.1) y.1 + mul (adj x.2.1) y.2.1 + mul (adj x.2.2) y.2.2

theorem flip (x y : Space) : h y x = adj (h x y) := by
  simp only [h,adj_add,adj_mul,adj_adj]

theorem self (x : Space) : h x x = center (energy x) := by
  simp only [h,energy,adj_self_mul,center_add]

theorem h_add (x y z : Space) : h x (y+z) = h x y + h x z := by
  simp only [h,Prod.fst_add,Prod.snd_add,mul_add_right]
  abel

theorem h_smul (x y : Space) (t : ℝ) : h x (t • y) = t • h x y := by
  simp only [h,Prod.smul_fst,Prod.smul_snd,mul_smul_right,smul_add]

def complex : Space →ₗ[ℝ] Space where
  toFun x := (x.2.2,Complex.I • x.2.1,-x.1)
  map_add' x y := by simp [smul_add,add_comm]
  map_smul' t x := by simp [smul_comm Complex.I t]

def right (q : Quat) : Space →ₗ[ℝ] Space where
  toFun x := (mul x.1 q,mul x.2.1 q,mul x.2.2 q)
  map_add' x y := by simp [mul_add_left]
  map_smul' t x := by simp [mul_smul_left]

theorem form_eq (x y : Space) : h x (complex y) = form x y := by
  have hn (a b : Quat) : mul a (-b) = -mul a b := by
    simpa only [neg_one_smul] using mul_smul_right (-1) a b
  simp [complex,h,form,skew,sub_eq_add_neg,hn]

theorem I_dot (x y : Quat) :
    mul (adj (Complex.I • x)) (Complex.I • y) = mul (adj x) y := by
  have hf (u : Quat) : Complex.I • u = mul (Complex.I • e) u := by rw [smul_mul,e_mul]
  rw [hf,hf y,adj_mul,← mul_assoc' (adj x),mul_assoc' (adj (Complex.I • e)),adj_self_mul]
  simp [size,center,mul,e]

theorem inner_iso (x y : Space) : h (complex x) (complex y) = h x y := by
  have he (u v : Quat) : mul (adj (-u)) (-v) = mul (adj u) v := by simp [adj,mul]
  simp only [h,complex,LinearMap.coe_mk,AddHom.coe_mk,he,I_dot]
  abel

def datum : Datum Space where
  dot := LinearMap.mk₂ ℝ (fun x y ↦ (h x y).1.re)
    (by intro x y z; rw [flip z,h_add,adj_add,← flip,← flip]; rfl)
    (by intro t x y; rw [flip y,h_smul,adj_smul,← flip];simp)
    (by intro x y z; rw [h_add]; rfl)
    (by intro t x y; rw [h_smul];simp)
  symm x y := by change (h x y).1.re = (h y x).1.re; rw [flip x]; rfl
  pos x hx := by
    change 0 < (h x x).1.re
    rw [self]
    change 0 < energy x
    by_contra! hn
    have h₁ := size_nonneg x.1
    have h₂ := size_nonneg x.2.1
    have h₃ := size_nonneg x.2.2
    unfold energy at hn
    exact hx (Prod.ext (size_zero _ (by linarith))
      (Prod.ext (size_zero _ (by linarith)) (size_zero _ (by linarith))))
  J := complex
  sq x := by simp [complex,smul_smul,Complex.I_mul_I]; rfl
  iso x y := congrArg (fun q : Quat ↦ q.1.re) (inner_iso x y)
  R := right

def hermitian : Hermitian datum where
  h := h
  re _ _ := rfl
  flip := flip
  add := h_add
  smul := h_smul
  right x y q := by
    change h x (right q y) = _
    simp [h,right,mul_assoc',mul_add_left]
  iso := inner_iso

theorem dot_self (x : Space) : datum.dot x x = energy x := by
  rw [← hermitian.re]
  change (h x x).1.re = _
  rw [self]
  rfl

abbrev G := datum.G
abbrev K := datum.K

theorem preserves (g : G) (x y : Space) : form (g x) (g y) = form x y := by
  rw [← form_eq,← form_eq]
  exact hermitian.invariance g x y

theorem compact (k : K) (x : Space) : energy (k.val x) = energy x := by
  rw [← dot_self,← dot_self]
  exact (datum.mem_K _).mp k.property _ _

end BMSZ.Analysis.Principal.Model.Witt.Three
