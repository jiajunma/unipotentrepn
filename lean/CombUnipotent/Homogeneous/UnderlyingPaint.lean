import CombUnipotent.Homogeneous.QuasiDomain

/-! # Independence of the underlying extended painting from the extra bit -/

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

def extPaint := Theory.GoodIntegral.source hi C.gradingSignature
  (t,⟨0,zero_permitted xs b⟩)

omit [FiniteDimensional ℂ V] in
theorem extPaint_spec :
    (extPaint hi t).kind = b ∧ (extPaint hi t).sign = C.gradingSignature :=
  label_source hi _ _

omit [FiniteDimensional ℂ V] in
theorem source_eq_extPaint : Theory.GoodIntegral.source hi _ a = extPaint hi a.1 := by
  rw [extPaint]
  cases hr : quaternionic b
  · simp only [Theory.GoodIntegral.source,hr,Bool.false_eq_true,↓reduceDIte]
  · have h : a.2.val = 0 := congrArg Fin.val (Theory.GoodIntegral.star_twist _ a hr)
    have e : a.2 = (⟨0,zero_permitted xs b⟩ : Fin (twists xs b)) := Fin.ext h
    exact congrArg (Theory.GoodIntegral.source hi _) (Prod.ext rfl e)

def extCycle : Classes (orbitBundles (dataCover C b) (bvCols xs (Counting.root b))) :=
  cycleAt hb (extPaint_spec hi t).1 (extPaint_spec hi t).2.symm he

theorem labelClass_ext :
    labelClass hb hi a = extCycle hb hi (twist_permitted a) a.1 := by
  rw [labelClass_eq,extCycle,cycleAt_eq_iff,source_eq_extPaint]

theorem extCycle_zero :
    extCycle hb hi (zero_permitted xs b) t =
      plainCycle hb (extPaint_spec hi t).1 (extPaint_spec hi t).2.symm := rfl

end BMSZ.Homogeneous
