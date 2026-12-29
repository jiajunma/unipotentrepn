import CombUnipotent.Homogeneous.UnderlyingPaint

/-! # Evaluation of the two geometric parametrizations of Proposition 4.11 -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

open Counting Construction DualPart

variable (hb : Realizes C b) (hi : OrbitInput xs (Counting.root b))
  (hk : p.kind = b) (hs : C.gradingSignature = p.sign)
  {e : Fin 2} (he : e.val < twists xs b)

open Counting.BlockSigns Stabilizer
variable (a d : Labels xs b C.gradingSignature)

variable (hq : Quasi xs (Counting.root b))

variable (t : ExtendedAt xs b C.gradingSignature)

theorem double_permitted (h : b = .B ∨ b = .D ∧ xs ≠ []) (e : Fin 2) :
    e.val < twists xs b := by
  rw [twists,ite_eq_left h]
  exact e.isLt

theorem quasiDouble_apply (h : b = .B ∨ b = .D ∧ xs ≠ []) (e : Fin 2) :
    (quasiDouble hb hi hq h (t,e)).val = extCycle hb hi (double_permitted h e) t := by
  change labelClass hb hi (doubleLabels h _ (t,e)) = _
  rw [labelClass_ext,extCycle,extCycle,cycleAt_eq_iff,doubleLabels_bit]
  rfl

theorem quasiSingle_apply (h : ¬ (b = .B ∨ b = .D ∧ xs ≠ [])) :
    (quasiSingle hb hi hq h t).val =
      plainCycle hb (extPaint_spec hi t).1 (extPaint_spec hi t).2.symm := by
  change labelClass hb hi (singleLabels h _ t) = _
  rw [labelClass_ext,extCycle,plainCycle,cycleAt_eq_iff,singleLabels_trivial]
  rfl

end BMSZ.Homogeneous
