import CombUnipotent.Cayley.Project

/-! # Transport of sl₂ relations to the space of linear maps -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

variable {A B D : Module.End ℂ V} {u v : Module.End ℂ V}

def delta (A B : Module.End ℂ V) : Module.End ℂ (Module.End ℂ V) :=
  LinearMap.mulLeft ℂ B - LinearMap.mulRight ℂ A

theorem delta_apply (A B u : Module.End ℂ V) : delta A B u = B*u - u*A := rfl

theorem delta_zero : delta A B u = 0 ↔ ∀ x, B (u x) = u (A x) :=
  sub_eq_zero.trans LinearMap.ext_iff

theorem delta_one (A : Module.End ℂ V) : delta A A 1 = 0 := by simp [delta_apply]

theorem delta_comp (A B D u v : Module.End ℂ V) :
    delta A D (v*u) = delta B D v * u + v * delta A B u := by
  simp only [delta_apply,mul_sub,sub_mul,mul_assoc]
  abel

theorem delta_bracket (A B C D u : Module.End ℂ V) :
    delta A B (delta C D u) - delta C D (delta A B u) =
      delta (A*C-C*A) (B*D-D*B) u := by
  simp only [delta_apply,mul_sub,sub_mul,mul_assoc]
  abel

theorem delta_scale (z : ℂ) (A B u : Module.End ℂ V) :
    delta (z • A) (z • B) u = z • delta A B u := by
  rw [delta_apply,delta_apply,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem compose_left (hv : delta B D v = 0) (hu : u ∈ range (delta A B)) :
    v*u ∈ range (delta A D) := by
  obtain ⟨a,rfl⟩ := hu
  exact ⟨v*a,by rw [delta_comp _ B,hv,zero_mul,zero_add]⟩

theorem compose_right (hv : v ∈ range (delta B D)) (hu : delta A B u = 0) :
    v*u ∈ range (delta A D) := by
  obtain ⟨a,rfl⟩ := hv
  exact ⟨a*u,by rw [delta_comp _ B,hu,mul_zero,add_zero]⟩

def Action.hom (p q : Action V) : Action (Module.End ℂ V) where
  H := delta p.H q.H
  E := delta p.E q.E
  F := delta p.F q.F
  ef u := by
    rw [delta_bracket,show p.E*p.F - p.F*p.E = p.H from LinearMap.ext p.ef,
      show q.E*q.F - q.F*q.E = q.H from LinearMap.ext q.ef]
  he u := by
    rw [delta_bracket,show p.H*p.E - p.E*p.H = (2:ℂ) • p.E from LinearMap.ext p.he,
      show q.H*q.E - q.E*q.H = (2:ℂ) • q.E from LinearMap.ext q.he,delta_scale]
  hf u := by
    rw [delta_bracket,show p.H*p.F - p.F*p.H = -(2:ℂ) • p.F from LinearMap.ext p.hf,
      show q.H*q.F - q.F*q.H = -(2:ℂ) • q.F from LinearMap.ext q.hf,delta_scale]

end BMSZ.Cayley
