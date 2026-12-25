import CombUnipotent.Orbit.SpectralCartan

/-! # Passing from the normalized grading to the Cartan operator L -/

noncomputable section

namespace BMSZ.Orbit.Hermitian.Grading
open ClassicalSpace LinearMap
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Hermitian V}
  {J : V →ₗ⋆[ℂ] V} {d : ℂ} (G : Grading Q J d)

def L : Module.End ℂ V := phase d • G.S

theorem action (x : V) : G.L x = phase d • G.S x := rfl

theorem sq (hd : d = 1 ∨ d = -1) (x : V) : G.L (G.L x) = d • x := by
  have hp : phase d * phase d = d := by
    rcases hd with hd|hd <;> norm_num [hd,phase,Complex.I_mul_I]
  rw [action,action,map_smul,G.square,smul_smul,hp]

theorem commute (hd : d = 1 ∨ d = -1) (x : V) : J (G.L x) = G.L (J x) := by
  have hp : conj (phase d) = phase d * d := by
    rcases hd with hd|hd <;> norm_num [hd,phase]
  rw [action,action,map_smulₛₗ,G.conjugation,smul_smul,hp]

theorem invariant (hd : d = 1 ∨ d = -1) (x y : V) : Q.B (G.L x) (G.L y) = Q.B x y := by
  have hp : phase d * conj (phase d) = 1 := by
    rcases hd with hd|hd <;> norm_num [hd,phase]
  rw [action,action,Q.smul,Q.smul_right,G.isometry,← mul_assoc,hp,one_mul]

variable {B : LinearMap.BilinForm ℂ V}

theorem isometry_B (hd : d = 1 ∨ d = -1) (hj : Function.Surjective J)
    (hb : ∀ x y, Q.B x y = phase d * B x (J y)) (x y : V) :
    B (G.L x) (G.L y) = B x y := by
  have hp : phase d ≠ 0 := by unfold phase; split <;> simp
  obtain ⟨y,rfl⟩ := hj y
  apply mul_left_cancel₀ hp
  rw [← G.commute hd,← hb,← hb,G.invariant hd]

theorem positive_B (hb : ∀ x y, Q.B x y = phase d * B x (J y)) (x : V) (hx : x ≠ 0) :
    0 < (B (G.L x) (J x)).re := by
  rw [action,map_smul,LinearMap.smul_apply,smul_eq_mul,← hb]
  exact G.positive x hx

end BMSZ.Orbit.Hermitian.Grading
