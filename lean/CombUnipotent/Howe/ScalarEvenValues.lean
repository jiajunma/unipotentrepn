import CombUnipotent.Howe.ScalarEvenPath
import CombUnipotent.Howe.ScalarEvenDirections

/-! # Differentiating a compact coordinate word -/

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
open SiegelLength SiegelGraph
open scoped Matrix.Norms.Operator

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}
variable (E : SiegelWitt.Basis u (form m))
variable (S : ScalarSection u 1 L) {r : ℝ}
  (hn : ∀ p, u.frame.native.char 1 p = ((‖(plane u.frame.native).det p‖ ^ r : ℝ) : ℂ))

/-- Coordinate functions on the actual compact subgroup. -/
def entry (i : Fin m × Fin m) (a : R.native.K) : ℂ := E.Z a i.1 i.2

/-- The operation on an evaluated word, before multiplying by two. -/
def response (r : ℝ) (i j : Fin m) {I : Type} [DecidableEq I] (U : Finset I)
    (w : I → Fin m × Fin m) (a : R.native.K) : ℂ :=
  (r:ℂ) * E.Z a i j * (∏ t ∈ U, entry E (w t) a) +
    ∑ t ∈ U, (∏ p ∈ U.erase t, entry E (w p) a) •
      (E.Z a (w t).1 j * E.Z a i (w t).2 - Matrix.single i j (1:ℂ) (w t).1 (w t).2)

include hn in
/-- The derivative on a section whose restriction is an arbitrary word. -/
theorem word_derivative (i j : Fin m) {I : Type} [DecidableEq I] (U : Finset I)
    (w : I → Fin m × Fin m) {v : L.X} (hv : SiegelMinor.read S v = ∏ t ∈ U, entry E (w t))
    (hr : (form m).sharp (Matrix.single i j 1) = (Matrix.single i j 1)ᴴ) (a : R.native.K) :
    HasDerivAt (fun x ↦ S.compact (L.τ (path E (Matrix.single i j 1) hr x) v) a)
      (response E r i j U w a) 0 := by
  let Y : Matrix (Fin m) (Fin m) ℂ := Matrix.single i j 1
  let g := path E Y hr
  let B := fun x ↦ move E E.frame.bottom a (g x)
  have hg : g 0 = 1 := start E Y hr
  have hb : B 0 = 1 := by rw [show B 0 = move E E.frame.bottom a (g 0) from rfl,hg,lower]
  choose c hc he using fun x ↦ evaluate E S hn a (g x)
  have hc₀ : E.Z (c 0) = E.Z a := by rw [← hc,hg,lower,upper,inv_one,mul_one]
  have hy : (form m).sharp (E.Z a) * E.Z a = 1 := by
    rw [(E.real a).compatible,(E.real a).unitary]
  have ht : Tangent (E.Z ∘ c)
      (E.Z a * ((form m).sharp Y * E.Z a - (form m).sharp (E.Z a) * Y)) := by
    rw [show E.Z ∘ c = _ from (funext hc).symm]
    exact tangent_quotient E Y hr a
  have hv' (x) : S.compact v (c x) = ∏ t ∈ U, entry E (w t) (c x) := by
    rw [show S.compact v (c x) = _ from congrFun hv (c x),Finset.prod_apply]
  let D := fun t ↦ E.Z a (w t).1 j * E.Z a i (w t).2 -
    Matrix.single i j (1:ℂ) (w t).1 (w t).2
  have hd (t) : HasDerivAt (fun x ↦ entry E (w t) (c x)) (D t) 0 := by
    have hz := ht (w t).1 (w t).2
    rw [show (E.Z a * ((form m).sharp Y * E.Z a - (form m).sharp (E.Z a) * Y))
      (w t).1 (w t).2 = D t from single_motion (transpose m) _ hy i j _ _] at hz
    exact hz
  have hp := HasDerivAt.fun_finsetProd (u := U) (f := fun t x ↦ entry E (w t) (c x))
    (f' := D) (fun t _ ↦ hd t)
  have hf := real_jacobian (M := B) (E.real a).compatible hr hb (tangent_lower E Y hr a) r
  rw [(single_coordinate (transpose m) (E.Z a) i j).1] at hf
  have hp' := hf.fun_mul hp
  rw [hb,Matrix.det_one,norm_one,inv_one,Real.one_rpow,Complex.ofReal_one,one_mul] at hp'
  change HasDerivAt (fun x ↦ S.compact (L.τ (g x) v) a) _ 0
  simp_rw [he,hv']
  simpa only [entry,hc₀,response,D] using hp'

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
