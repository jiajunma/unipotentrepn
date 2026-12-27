import CombUnipotent.Analysis.HeisenbergComposition

/-! # Quadratic phases on the real Schrödinger space -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Shear

def shift (c : Coord l) : Point l ≃* Point l where
  toFun a := ⟨a.q,a.p-c*a.q,a.z⟩
  invFun a := ⟨a.q,a.p+c*a.q,a.z⟩
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by
    have hd (v w x : Coord l) : dot (v-w) x = dot v x - dot w x := by
      simp [dot,sub_mul,Finset.sum_sub_distrib]
    have hc : dot (c*a.q) b.q = dot (c*b.q) a.q :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.mul_apply]; ring
    simp only [Point.mul_def,mul_add,hd,hc]
    congr 1 <;> abel

def quadratic (c x : Coord l) : ℝ := dot (c*x) x * (1/2)

theorem tempered (c : Coord l) :
    Function.HasTemperateGrowth (fun x ↦ chi (quadratic c x)) := by
  apply Complex.hasTemperateGrowth_exp_mul_I.comp
  have h (i : Fin l) : Function.HasTemperateGrowth (fun x : Coord l ↦ x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).hasTemperateGrowth
  exact (Function.HasTemperateGrowth.sum (s := Finset.univ)
    (f := fun i (x : Coord l) ↦ c i * x i * x i)
    fun i _ ↦ ((Function.HasTemperateGrowth.const (c i)).mul (h i)).mul (h i)).mul
      (Function.HasTemperateGrowth.const ((1:ℝ)/2))

def mult (c : Coord l) : Model l →L[ℂ] Model l :=
  SchwartzMap.smulLeftCLM ℂ (fun x ↦ chi (quadratic c x))

theorem mult_apply (c : Coord l) (u : Model l) (x : Coord l) :
    mult c u x = chi (quadratic c x) * u x := by
  simp only [mult,SchwartzMap.smulLeftCLM_apply (tempered c),smul_eq_mul]

theorem mult_inv (c : Coord l) (u : Model l) : mult c (mult (-c) u) = u := by
  ext x
  rw [mult_apply,mult_apply,← mul_assoc,← chi_add]
  simp [quadratic,dot,Finset.sum_neg_distrib]

def op (c : Coord l) : Model l ≃L[ℂ] Model l :=
  ContinuousLinearEquiv.ofContinuousLinearMap (mult c) (mult (-c))
    (by ext1 u; exact mult_inv c u)
    (by ext1 u; simpa using mult_inv (-c) u)

theorem iso (c : Coord l) (u v : Model l) : pairing (op c u) (op c v) = pairing u v := by
  change pairing (mult c u) (mult c v) = _
  unfold pairing
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mult_apply,mult_apply,star_mul,mul_comm (star (v _)),mul_mul_mul_comm,chi_star,one_mul]

theorem phase_eq (c : Coord l) (a : Point l) (x : Coord l) :
    quadratic c x + phase a x = phase (shift c a) x + quadratic c (x + √2 • a.q) := by
  have hd (v w y : Coord l) : dot (v-w) y = dot v y - dot w y := by
    simp [dot,sub_mul,Finset.sum_sub_distrib]
  have hc : dot (c*x) a.q = dot (c*a.q) x :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.mul_apply]; ring
  change _ = phase ⟨a.q,a.p-c*a.q,a.z⟩ x + _
  simp only [quadratic,phase,mul_add,mul_smul_comm,hd,add_dot,dot_add,smul_dot,dot_smul,hc]
  linear_combination -(dot (c*a.q) a.q / 2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem cov (c : Coord l) (a : Point l) (u : Model l) :
    op c (rho a u) = rho (shift c a) (op c u) := by
  change mult c (rho a u) = rho (shift c a) (mult c u)
  ext x
  rw [mult_apply,rho_apply,rho_apply,mult_apply,← mul_assoc,← chi_add,phase_eq,chi_add,mul_assoc]
  rfl

def lift (c : Coord l) : Implementer l := ⟨op c,shift c,iso c,cov c⟩

end Shear

end BMSZ.Analysis.Heisenberg
