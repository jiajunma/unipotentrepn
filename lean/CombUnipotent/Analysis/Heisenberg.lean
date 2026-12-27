import CombUnipotent.Analysis.VacuumIntegral

/-!
# The Heisenberg law in §6.1

Use the real symplectic frame e, f = -L e and the central character exp(i z).
The multiplication has the full alternating form as its central term.
The two square roots of two in the Schrödinger action account for this choice.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Finset
open scoped SchwartzMap

variable {l : ℕ}

def dot (p x : Coord l) := ∑ i, p i * x i

theorem dot_comm (p x : Coord l) : dot p x = dot x p := by
  simp only [dot,mul_comm]

@[simp] theorem dot_zero (p : Coord l) : dot p 0 = 0 := by simp [dot]
@[simp] theorem zero_dot (x : Coord l) : dot 0 x = 0 := by simp [dot]

theorem dot_add (p x y : Coord l) : dot p (x+y) = dot p x + dot p y := by
  simp [dot,mul_add,sum_add_distrib]

theorem add_dot (p q x : Coord l) : dot (p+q) x = dot p x + dot q x := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_smul (p x : Coord l) (a : ℝ) : dot p (a • x) = a * dot p x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm a]

theorem smul_dot (p x : Coord l) (a : ℝ) : dot (a • p) x = a * dot p x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

/-- A point of the coordinate Heisenberg group. -/
@[ext] structure Point (l : ℕ) where
  q : Coord l
  p : Coord l
  z : ℝ

namespace Point

instance : Mul (Point l) where
  mul a b := ⟨a.q + b.q, a.p + b.p, a.z + b.z + (dot b.p a.q - dot a.p b.q)⟩

instance : One (Point l) := ⟨⟨0,0,0⟩⟩
instance : Inv (Point l) := ⟨fun a ↦ ⟨-a.q,-a.p,-a.z⟩⟩

theorem mul_def (a b : Point l) :
    a * b = ⟨a.q + b.q, a.p + b.p, a.z + b.z + (dot b.p a.q - dot a.p b.q)⟩ := rfl

instance : Group (Point l) where
  mul_assoc a b c := by
    simp only [mul_def,dot_add,add_dot,add_assoc]
    congr 1
    ring
  one_mul a := by
    change Point.mk 0 0 0 * a = a
    simp [mul_def]
  mul_one a := by
    change a * Point.mk 0 0 0 = a
    simp [mul_def]
  inv_mul_cancel a := by
    change Point.mk (-a.q) (-a.p) (-a.z) * a = Point.mk 0 0 0
    simp [mul_def,dot]

end Point

def phase (a : Point l) (x : Coord l) :=
  a.z + √2 * dot a.p x + dot a.p a.q

def chi (r : ℝ) : ℂ := Complex.exp (r * Complex.I)

@[simp] theorem chi_zero : chi 0 = 1 := by simp [chi]

theorem chi_add (x y : ℝ) : chi (x+y) = chi x * chi y := by
  simp [chi,add_mul,Complex.exp_add]

@[simp] theorem norm_chi (r : ℝ) : ‖chi r‖ = 1 := by simp [chi]

theorem chi_star (r : ℝ) : chi r * star (chi r) = 1 := by
  rw [← starRingEnd_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_chi]
  simp

theorem phase_mul (a b : Point l) (x : Coord l) :
    phase (a*b) x = phase a x + phase b (x+√2 • a.q) := by
  simp only [phase,Point.mul_def,dot_add,add_dot,dot_smul]
  linear_combination -(dot b.p a.q) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem phase_tempered (a : Point l) :
    Function.HasTemperateGrowth (fun x ↦ chi (phase a x)) := by
  have h : Function.HasTemperateGrowth (dot a.p) :=
    Function.HasTemperateGrowth.sum (s := univ) (f := fun i (x : Coord l) ↦ a.p i * x i)
      fun i _ ↦ (Function.HasTemperateGrowth.const (a.p i)).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l ↦ ℝ) i).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_exp_mul_I.comp
    (((Function.HasTemperateGrowth.const a.z).add
      ((Function.HasTemperateGrowth.const (√2)).mul h)).add
        (Function.HasTemperateGrowth.const (dot a.p a.q)))

/-- The action is a continuous linear map on the Schwartz space. -/
def rho (a : Point l) : Model l →L[ℂ] Model l :=
  (SchwartzMap.smulLeftCLM ℂ (fun x ↦ chi (phase a x))).comp
    (SchwartzMap.compSubConstCLM ℂ (-(√2 • a.q)))

theorem rho_apply (a : Point l) (u : Model l) (x : Coord l) :
    rho a u x = chi (phase a x) * u (x+√2 • a.q) := by
  rw [rho,ContinuousLinearMap.comp_apply,SchwartzMap.smulLeftCLM_apply_apply
    (phase_tempered a),SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,smul_eq_mul]

@[simp] theorem rho_one (u : Model l) : rho 1 u = u := by
  ext x
  change rho (Point.mk 0 0 0) u x = _
  simp [rho_apply,phase]

theorem rho_mul (a b : Point l) (u : Model l) : rho (a*b) u = rho a (rho b u) := by
  ext x
  rw [rho_apply,phase_mul,chi_add,rho_apply,rho_apply,Point.mul_def]
  simp only [smul_add,add_assoc,mul_assoc]

theorem rho_center (z : ℝ) (u : Model l) :
    rho (Point.mk 0 0 z) u = chi z • u := by
  ext x
  simp [rho_apply,phase]

/-- The inverse is the action of the inverse group element. -/
def action (a : Point l) : Model l ≃L[ℂ] Model l :=
  ContinuousLinearEquiv.ofContinuousLinearMap (rho a) (rho a⁻¹)
    (by ext1 u; simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ← rho_mul,mul_inv_cancel,rho_one])
    (by ext1 u; simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      ← rho_mul,inv_mul_cancel,rho_one])

end BMSZ.Analysis.Heisenberg
