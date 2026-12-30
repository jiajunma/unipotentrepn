import CombUnipotent.Howe.ScalarEvenFrame

/-! # Real noncompact directions in the ordinary Witt coordinates -/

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
open Module SiegelGenerator SiegelGraph SiegelSeed SiegelLength
open BMSZ.Analysis.Symplectic BMSZ.Analysis.Symplectic.Two
open BMSZ.Analysis.Polar.Lie
open scoped Matrix.Norms.Operator

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}
variable (E : SiegelWitt.Basis u (form m))

variable (Y : Matrix (Fin m) (Fin m) ℂ)

/-- Off-diagonal blocks relative to the two projected copies of the plane. -/
def off : End ℂ R.V :=
  (SiegelRotation.split E).symm.toLinearMap.comp
    ((Y.mulVecLin.comp E.frame.bottom).prod (((form m).sharp Y).mulVecLin.comp E.frame.top))

theorem top (v : R.V) : E.frame.top (off E Y v) = Y *ᵥ E.frame.bottom v :=
  congrArg Prod.fst ((SiegelRotation.split E).apply_symm_apply
    (Y *ᵥ E.frame.bottom v,(form m).sharp Y *ᵥ E.frame.top v))

theorem bottom (v : R.V) : E.frame.bottom (off E Y v) = (form m).sharp Y *ᵥ E.frame.top v :=
  congrArg Prod.snd ((SiegelRotation.split E).apply_symm_apply
    (Y *ᵥ E.frame.bottom v,(form m).sharp Y *ᵥ E.frame.top v))

/-- These blocks are infinitesimal isometries of the split form. -/
theorem skew (v w : R.V) : R.space.B (off E Y v) w + R.space.B v (off E Y w) = 0 := by
  simp only [E.bilinear,top,bottom,SiegelBlock.bilinear,(form m).square]
  ring

variable (hr : (form m).sharp Y = Yᴴ)
include hr

theorem skew_real (v w : R.V) :
    R.space.B (off E Y v) (R.space.J w) + R.space.B v (R.space.J (off E Y w)) = 0 := by
  simp only [E.hermitian,top,bottom,SiegelBlock.hermitian,hr,Matrix.conjTranspose_conjTranspose]
  ring

theorem commutes (w : R.V) : R.space.J (off E Y w) = off E Y (R.space.J w) := by
  apply sub_eq_zero.mp
  apply SiegelBlock.separates
  intro v
  rw [map_sub,sub_eq_zero]
  exact add_left_cancel ((skew_real E Y hr v w).trans (skew E Y v (R.space.J w)).symm)

omit hr

/-- The Lie algebra element on the given real space. -/
def element (h : (form m).sharp Y = Yᴴ) : real R.space :=
  ⟨off E Y,skew E Y,commutes E Y h⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
