import CombUnipotent.Analysis.NativeRallisFlagNatural

/-! # Invariance of the positive square root of the modulus -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

open Analysis.OpenCell.Induction Cutoff Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U B V : ClassicalGroup} {s : Kind} {xs ys : DualPart} {q r : Orbit.Signs}
  {F : Family A U R s xs q} {G : Family B V R s ys r}
  {i : Cases s xs} {j : Cases s ys}
  {u : F.Coordinates i} {v : G.Coordinates j}

namespace Move
variable (m : Move u v)

theorem half_modulus (hn : 0 < R.sig.dim) (a : u.frame.native.large) :
    u.frame.native.char 1 a =
      ((‖SiegelCharacter.determinant u.frame.native a‖ ^
        NativePlane.power R.sig : ℝ) : ℂ) := by
  let p := u.frame.native
  have he : p.forms.HasExponent p.space (p.splitCoordinates.middle p.space p.form)
      p.diagonal p.paper 1 0 := by
    intro t
    rw [MonoidHom.one_apply,norm_one,Real.rpow_zero]
  have hx := p.induced_power he hn a
  rw [add_zero,← p.siegel_block] at hx
  have ha : (1 : p.large →* ℂ) a = (‖(1 : p.large →* ℂ) a‖ : ℂ) := by simp
  exact (SiegelCharacter.scalar_is_real p ha).trans (congrArg Complex.ofReal hx)

theorem char (hn : 0 < R.sig.dim) (ψ : v.frame.native.large →* ℂ)
    (a : u.frame.native.large) :
    u.frame.native.char (m.pull ψ) a = v.frame.native.char ψ (m.change a) := by
  have eq (b : u.frame.native.large) :
      u.frame.native.char 1 b = v.frame.native.char 1 (m.change b) := by
    rw [half_modulus hn,half_modulus hn,m.determinant]
  have e := eq a
  simp only [NativePlane.char,induce,mul_one] at e
  simp only [NativePlane.char,induce,MonoidHom.mul_apply,e]
  rfl

end Move

end BMSZ.Theory.SiegelSeed
