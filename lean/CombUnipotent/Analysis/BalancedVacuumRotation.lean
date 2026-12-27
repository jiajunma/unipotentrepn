import CombUnipotent.Analysis.BalancedVacuumGeometry

/-! # Rotations of a quaternionic line in the compact real group -/

noncomputable section
namespace BMSZ.ClassicalSpace
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

namespace Rotor

theorem h_add (x y z : V) : C.h (x+y) z = C.h x z + C.h y z := by simp [h]
theorem h_add' (x y z : V) : C.h x (y+z) = C.h x y + C.h x z := by simp [h]
theorem h_smul (r : ℂ) (x y : V) : C.h (r • x) y = r * C.h x y := by simp [h]
theorem h_smul' (r : ℂ) (x y : V) : C.h x (r • y) = conj r * C.h x y := by simp [h]

theorem h_J (x y : V) : C.h (C.J x) (C.J y) = conj (C.h x y) := by
  rw [h,← C.comm,C.B_J]
  rfl

theorem h_L (x y : V) : C.h (C.L x) (C.L y) = C.h x y :=
  (C.mem_compactGroup.mp C.inverter_compact).2 x y

theorem h_ne {x : V} (hx : x ≠ 0) : C.h x x ≠ 0 :=
  fun he ↦ (C.h_pos hx).ne' (congrArg Complex.re he)

theorem h_J_self (hq : C.ε * C.d = -1) (x : V) : C.h x (C.J x) = 0 := by
  have he := h_J C (C.J x) x
  rw [C.J_sq,hq,h_smul,C.h_conj] at he
  linear_combination -he / 2

def project (x : V) : Module.End ℂ V where
  toFun y := (C.h y x / C.h x x) • x
  map_add' y z := by rw [h_add,add_div,add_smul]
  map_smul' t y := by rw [h_smul,mul_div_assoc,smul_smul]; rfl

theorem project_self {x : V} (hx : x ≠ 0) : project C x x = x := by
  change (C.h x x / C.h x x) • x = x
  rw [div_self (h_ne C hx),one_smul]

theorem project_zero {x y : V} (h : C.h y x = 0) : project C x y = 0 := by
  change (C.h y x / C.h x x) • x = 0
  rw [h,zero_div,zero_smul]

theorem project_adjoint (x y z : V) :
    C.h (project C x y) z = C.h y (project C x z) := by
  change C.h ((C.h y x / C.h x x) • x) z = C.h y ((C.h z x / C.h x x) • x)
  rw [h_smul,h_smul',map_div₀,C.h_conj,C.h_conj]
  ring

theorem project_J (x y : V) : C.J (project C x y) = project C (C.J x) (C.J y) := by
  change C.J ((C.h y x / C.h x x) • x) = (C.h (C.J y) (C.J x) / C.h (C.J x) (C.J x)) • C.J x
  rw [map_smulₛₗ,map_div₀,h_J,h_J]

theorem project_scale {c : ℂ} (hc : c ≠ 0) (x y : V) :
    project C (c • x) y = project C x y := by
  change (C.h y (c • x) / C.h (c • x) (c • x)) • c • x =
    (C.h y x / C.h x x) • x
  rw [h_smul',h_smul,h_smul',smul_smul]
  congr 1
  by_cases hz : C.h x x = 0
  · simp [hz]
  have h' : conj c ≠ 0 := by simpa using hc
  field_simp

theorem project_L {x : V} (hx : x ≠ 0) {c : ℂ} (hc : C.L x = c • x) (y : V) :
    C.L (project C x y) = project C x (C.L y) := by
  have hn : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at hc
    exact hx ((map_eq_zero_iff C.inverter.val C.inverter.val.injective).mp hc)
  rw [← project_scale C hn x (C.L y), ← hc]
  change C.L ((C.h y x / C.h x x) • x) = (C.h (C.L y) (C.L x) / C.h (C.L x) (C.L x)) • C.L x
  rw [map_smul,h_L,h_L]

end Rotor

/-- A nonzero vector on an L-eigenline and its quaternionic partner. -/
structure Rotor where
  quaternionic : C.ε * C.d = -1
  x : V
  nonzero : x ≠ 0
  phase : ℂ
  eigen : C.L x = phase • x

namespace Rotor
variable {C} (P : C.Rotor)

theorem partner_ne : C.J P.x ≠ 0 :=
  (map_ne_zero_iff C.J C.J_injective).mpr P.nonzero

theorem partner_eigen : C.L (C.J P.x) = conj P.phase • C.J P.x := by
  rw [← C.comm, P.eigen, map_smulₛₗ]

theorem partner_project (u : V) : C.J (project C (C.J P.x) u) = project C P.x (C.J u) := by
  rw [project_J,C.J_sq,P.quaternionic,project_scale C (by norm_num : (-1:ℂ) ≠ 0)]

def turn (z : ℂ) : Module.End ℂ V :=
  1 + (z-1) • project C P.x + (conj z-1) • project C (C.J P.x)

theorem turn_apply (z : ℂ) (u : V) : P.turn z u =
    u + (z-1) • project C P.x u + (conj z-1) • project C (C.J P.x) u := rfl

theorem turn_self (z : ℂ) : P.turn z P.x = z • P.x := by
  rw [P.turn_apply, project_self C P.nonzero, project_zero C (h_J_self C P.quaternionic _),
    smul_zero,add_zero,sub_smul,one_smul,add_sub_cancel]

theorem turn_partner (z : ℂ) : P.turn z (C.J P.x) = conj z • C.J P.x := by
  have h : C.h (C.J P.x) P.x = 0 := by rw [← C.h_conj,h_J_self C P.quaternionic,map_zero]
  rw [P.turn_apply, project_self C P.partner_ne, project_zero C h,
    smul_zero,add_zero,sub_smul,one_smul,add_sub_cancel]

theorem turn_J (z : ℂ) (u : V) : C.J (P.turn z u) = P.turn z (C.J u) := by
  simp only [turn_apply,map_add,map_smulₛₗ,P.partner_project,map_sub,map_one,
    starRingEnd_apply,star_star]
  rw [project_J,add_right_comm]

theorem turn_L (z : ℂ) (u : V) : C.L (P.turn z u) = P.turn z (C.L u) := by
  simp only [turn_apply,map_add,map_smul,project_L C P.nonzero P.eigen,
    project_L C P.partner_ne P.partner_eigen]

theorem turn_adjoint (z : ℂ) (u v : V) :
    C.h (P.turn z u) v = C.h u (P.turn (conj z) v) := by
  simp only [turn_apply,h_add,h_add',h_smul,h_smul',project_adjoint,map_sub,map_one,
    starRingEnd_apply,star_star]

theorem turn_one (u : V) : P.turn 1 u = u := by simp [turn_apply]

theorem turn_mul (z w : ℂ) (u : V) : P.turn (z*w) u = P.turn z (P.turn w u) := by
  have he : P.turn z (project C P.x u) = z • project C P.x u := by
    rw [show project C P.x u = (C.h u P.x / C.h P.x P.x) • P.x from rfl,map_smul,P.turn_self,
      smul_comm]
  have he' : P.turn z (project C (C.J P.x) u) = conj z • project C (C.J P.x) u := by
    rw [show project C (C.J P.x) u =
      (C.h u (C.J P.x) / C.h (C.J P.x) (C.J P.x)) • C.J P.x from rfl,
      map_smul,P.turn_partner,smul_comm]
  rw [P.turn_apply w, map_add,map_add,map_smul,map_smul, he,he', P.turn_apply z,
    P.turn_apply,map_mul]
  module

end Rotor
end BMSZ.ClassicalSpace
