import CombUnipotent.Howe.ScalarEvenFrame

/-! # Normalized moving blocks for arbitrary real exponents -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Matrix ComplexConjugate
open SiegelLength
open scoped Matrix.Norms.Operator

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}
variable (E : SiegelWitt.Basis u (form m))

/-- Divide both moving blocks by the initial lower block on the right. -/
def move (T : R.V →ₗ[ℂ] (Fin m → ℂ)) (a : R.native.K) (g : R.G) :=
  E.frame.block T (a.val * g) * (E.frame.block E.frame.bottom a.val)⁻¹

theorem invertible (a : R.native.K) : IsUnit (E.frame.block E.frame.bottom a.val).det :=
  isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp ((E.down a).volume.trans_ne one_ne_zero))

theorem lower (a : R.native.K) : move E E.frame.bottom a 1 = 1 := by
  rw [move,mul_one,Matrix.mul_nonsing_inv _ (invertible E a)]

theorem upper (a : R.native.K) : move E E.frame.top a 1 = E.Z a := by
  rw [move,mul_one,E.graph,mul_assoc,Matrix.mul_nonsing_inv _ (invertible E a),mul_one]

theorem ratio {a c : R.native.K} {g : R.G} {p : u.frame.native.large}
    (he : a.val * g = p.val * c.val) :
    move E E.frame.top a g = E.Z c * move E E.frame.bottom a g := by
  rw [move,move,he,E.frame.product,E.frame.product,E.graph]
  simp only [mul_assoc]

theorem jacobian {a c : R.native.K} {g : R.G} {p : u.frame.native.large}
    (he : a.val * g = p.val * c.val) :
    ‖(move E E.frame.bottom a g).det‖ * ‖(plane u.frame.native).det p‖ = 1 := by
  rw [move,he,E.frame.product,Matrix.det_mul,Matrix.det_mul,E.frame.det,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv,norm_mul,norm_mul,norm_inv,
    (E.down a).volume,(E.down c).volume,inv_one,one_mul,mul_one]
  let d : u.frame.native.large →* ℂ := (plane u.frame.native).det
  change ‖d p⁻¹‖ * ‖d p‖ = 1
  rw [← norm_mul,← map_mul,inv_mul_cancel,map_one,norm_one]

variable (S : ScalarSection u 1 L) {r : ℝ}

/-- This evaluation uses the real power on the original inducing plane. -/
theorem evaluate (hn : ∀ p, u.frame.native.char 1 p =
    ((‖(plane u.frame.native).det p‖ ^ r : ℝ) : ℂ)) (a : R.native.K) (g : R.G) :
    ∃ c : R.native.K,
      move E E.frame.top a g * (move E E.frame.bottom a g)⁻¹ = E.Z c ∧
      ∀ v, S.compact (L.τ g v) a =
        ((‖(move E E.frame.bottom a g).det‖⁻¹ ^ r : ℝ) : ℂ) * S.compact v c := by
  obtain ⟨p,c,he⟩ := u.frame.native.decompose (a.val * g)
  change a.val * g = p.val * c.val at he
  have hj := jacobian E he
  have hu : IsUnit (move E E.frame.bottom a g).det :=
    isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp (left_ne_zero_of_mul_eq_one hj))
  refine ⟨c,?_,?_⟩
  · rw [ratio E he,mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]
  intro v
  rw [inv_eq_of_mul_eq_one_right hj,← hn p,← S.formula v p c,← S.translate]
  change S.compact (L.τ a.val (L.τ g v)) 1 = S.compact (L.τ (p.val * c.val) v) 1
  rw [← he,map_mul]
  rfl

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
