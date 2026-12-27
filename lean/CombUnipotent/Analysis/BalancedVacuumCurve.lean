import CombUnipotent.Analysis.BalancedVacuumRotation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Explicit one-parameter groups with compact quaternionic generators -/

noncomputable section
namespace BMSZ.ClassicalSpace.Rotor
open scoped ComplexConjugate
open Complex (I exp)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} (P : C.Rotor)

theorem turn_h {z : ℂ} (hz : ‖z‖ = 1) (x y : V) :
    C.h (P.turn z x) (P.turn z y) = C.h x y := by
  rw [P.turn_adjoint, ← P.turn_mul, Complex.conj_mul',hz,Complex.ofReal_one,one_pow,P.turn_one]

theorem turn_B {z : ℂ} (hz : ‖z‖ = 1) (x y : V) :
    C.B (P.turn z x) (P.turn z y) = C.B x y := by
  obtain ⟨u,hu⟩ := C.inverter.val.surjective x
  change C.L u = x at hu
  subst x
  obtain ⟨v,rfl⟩ := C.J_surjective y
  rw [← P.turn_L, ← P.turn_J]
  exact P.turn_h hz u v

def point (z : ℂ) (hz : ‖z‖ = 1) : C.realGroup :=
  ⟨{ P.turn z with
      invFun := P.turn (conj z)
      left_inv := fun x ↦ by
        change P.turn (conj z) (P.turn z x) = x
        rw [← P.turn_mul,Complex.conj_mul',hz,Complex.ofReal_one,one_pow,P.turn_one]
      right_inv := fun x ↦ by
        change P.turn z (P.turn (conj z) x) = x
        rw [← P.turn_mul,mul_comm,Complex.conj_mul',hz,Complex.ofReal_one,one_pow,P.turn_one] },
    P.turn_B hz,P.turn_J z⟩

theorem point_compact (z : ℂ) (hz : ‖z‖ = 1) :
    (P.point z hz).val ∈ C.compactGroup :=
  ⟨(P.point z hz).property,P.turn_L z⟩

def phaseAt (θ t : ℝ) : ℂ := exp ((t:ℂ) * (θ * I))

theorem conj_phaseAt (θ t : ℝ) : conj (phaseAt θ t) = phaseAt (-θ) t := by
  simp [phaseAt, ← Complex.exp_conj]

theorem phaseAt_unit (θ t : ℝ) : ‖phaseAt θ t‖ = 1 := by
  simp [phaseAt,Complex.norm_exp]

theorem phaseAt_one {z : ℂ} (hz : ‖z‖ = 1) : phaseAt z.arg 1 = z := by
  simpa [hz,phaseAt] using Complex.norm_mul_exp_arg_mul_I z

def path (θ t : ℝ) : C.realGroup := P.point (phaseAt θ t) (phaseAt_unit θ t)

theorem path_zero (θ : ℝ) : P.path θ 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change P.turn (phaseAt θ 0) x = x
  simp [phaseAt,P.turn_one]

theorem path_add (θ s t : ℝ) : P.path θ (s+t) = P.path θ s * P.path θ t := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change P.turn (phaseAt θ (s+t)) x = P.turn (phaseAt θ s) (P.turn (phaseAt θ t) x)
  rw [← P.turn_mul]
  simp [phaseAt,add_mul,Complex.exp_add]

def velocity (θ : ℝ) : Module.End ℂ V :=
  ((θ:ℂ) * I) • project C P.x + (((-θ:ℝ):ℂ) * I) • project C (C.J P.x)

theorem velocity_real (θ : ℝ) : C.IsReal (P.velocity θ) := by
  intro u
  simp only [velocity,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smulₛₗ,
    P.partner_project,map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [project_J,add_comm]
  simp

theorem velocity_L (θ : ℝ) (u : V) : C.L (P.velocity θ u) = P.velocity θ (C.L u) := by
  simp only [velocity,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    project_L C P.nonzero P.eigen,project_L C P.partner_ne P.partner_eigen]

theorem velocity_skew (θ : ℝ) (u v : V) :
    C.h (P.velocity θ u) v + C.h u (P.velocity θ v) = 0 := by
  simp only [velocity,LinearMap.add_apply,LinearMap.smul_apply,h_add,h_add',h_smul,h_smul',
    project_adjoint,map_mul,Complex.conj_ofReal,Complex.conj_I]
  ring

theorem velocity_compact (θ : ℝ) : P.velocity θ ∈ C.k := by
  refine C.mem_k.mpr ⟨?_,?_⟩
  · intro x y
    obtain ⟨u,hu⟩ := C.inverter.val.surjective x
    change C.L u = x at hu
    subst x
    obtain ⟨v,rfl⟩ := C.J_surjective y
    rw [← P.velocity_L, ← P.velocity_real θ]
    exact P.velocity_skew θ u v
  · ext x
    obtain ⟨u,hu⟩ := C.inverter.val.surjective x
    change C.L u = x at hu
    rw [← hu,C.theta_L,P.velocity_L]

theorem phaseAt_derivative (θ : ℝ) : HasDerivAt (phaseAt θ) ((θ:ℂ) * I) 0 := by
  simpa [phaseAt] using!
    (((hasDerivAt_id' (0:ℝ)).ofReal_comp).mul_const ((θ:ℂ) * I)).cexp

theorem path_derivative (θ : ℝ) (x : V) (f : V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t ↦ f ((P.path θ t).val x)) (f (P.velocity θ x)) 0 := by
  change HasDerivAt (fun t ↦ f (P.turn (phaseAt θ t) x)) _ 0
  simp only [turn_apply,velocity,map_add,map_smul,smul_eq_mul,
    LinearMap.add_apply,LinearMap.smul_apply,conj_phaseAt]
  simpa only [zero_add] using!
    (((hasDerivAt_const (0:ℝ) (f x)).add
      (((phaseAt_derivative θ).sub_const 1).mul_const (f (project C P.x x)))).add
      (((phaseAt_derivative (-θ)).sub_const 1).mul_const (f (project C (C.J P.x) x))))

end BMSZ.ClassicalSpace.Rotor
