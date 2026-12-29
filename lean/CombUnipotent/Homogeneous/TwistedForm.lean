import CombUnipotent.Homogeneous.OuterTwist

/-! # The determinant translates of a geometric cycle -/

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

def twistedTerms : AtForm C b xs :=
  outerDet hb he (termsAt hb hk hs)

theorem twistedTerms_marks :
    fixedMarks hb _ (twistedTerms hb hk hs he) = linearPre e p.cycle := by
  rw [twistedTerms,outerDet_marks,termsAt_marks]

theorem twistedTerms_nonneg (z : fixedPoints C b (bvCols xs (Counting.root b))) :
    0 ≤ twistedTerms hb hk hs he z :=
  outerDet_nonneg hb he (termsAt_nonneg hb hk hs) z

def cycleAt : Classes (orbitBundles (dataCover C b) (bvCols xs (Counting.root b))) :=
  fixedValue C b _ (twistedTerms hb hk hs he)

variable {q : Paint xs} (hk' : q.kind = b) (hs' : C.gradingSignature = q.sign)

theorem cycleAt_eq_iff {f : Fin 2} (hf : f.val < twists xs b) :
    cycleAt hb hk hs he = cycleAt hb hk' hs' hf ↔
      linearPre e p.cycle = linearPre f q.cycle := by
  rw [cycleAt,cycleAt,fixedValue_eq_iff hb,twistedTerms_marks,twistedTerms_marks]

theorem zero_permitted (xs : DualPart) (b : Analysis.Kind) :
    (0 : Fin 2).val < twists xs b := by
  unfold twists
  split <;> decide

def plainCycle := cycleAt hb hk hs (zero_permitted xs b)

theorem plainCycle_eq_iff :
    plainCycle hb hk hs = plainCycle hb hk' hs' ↔ p.cycle = q.cycle := by
  rw [plainCycle,plainCycle,cycleAt_eq_iff]
  simp [linearPre]

theorem plainCycle_self (h : MatchesPaint C p) :
    plainCycle h.1 rfl h.2 = geometricCycle h := by
  rw [plainCycle,cycleAt,twistedTerms,outerDet_zero,LinearMap.id_apply,termsAt_self]
  rfl

end BMSZ.Homogeneous
