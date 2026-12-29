import CombUnipotent.Homogeneous.Proposition411

/-! # The two domains of Proposition 4.11 and the counting formula -/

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

def doubleLabels (h : b = .B ∨ b = .D ∧ xs ≠ []) (z : Signs) :
    ExtendedAt xs b z × Fin 2 ≃ Labels xs b z :=
  Equiv.prodCongr (Equiv.refl _) (finCongr (by rw [twists,ite_eq_left h]))

def singleLabels (h : ¬ (b = .B ∨ b = .D ∧ xs ≠ [])) (z : Signs) :
    ExtendedAt xs b z ≃ Labels xs b z :=
  (Equiv.prodUnique _ (Fin 1)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finCongr (by rw [twists,ite_eq_right h])))

theorem doubleLabels_bit (h : b = .B ∨ b = .D ∧ xs ≠ []) (z : Signs)
    (t : ExtendedAt xs b z) (e : Fin 2) :
    Theory.GoodIntegral.twist z (doubleLabels h z (t,e)) = e := by
  apply Fin.ext
  rfl

theorem singleLabels_trivial (h : ¬ (b = .B ∨ b = .D ∧ xs ≠ [])) (z : Signs)
    (t : ExtendedAt xs b z) : Theory.GoodIntegral.twist z (singleLabels h z t) = 0 := by
  apply Fin.ext
  rfl

def quasiDouble (h : b = .B ∨ b = .D ∧ xs ≠ []) :
    ExtendedAt xs b C.gradingSignature × Fin 2 ≃ fixedPoints C b (bvCols xs (Counting.root b)) :=
  (doubleLabels h _).trans (quasiBijection hb hi hq)

def quasiSingle (h : ¬ (b = .B ∨ b = .D ∧ xs ≠ [])) :
    ExtendedAt xs b C.gradingSignature ≃ fixedPoints C b (bvCols xs (Counting.root b)) :=
  (singleLabels h _).trans (quasiBijection hb hi hq)

include hb hi hq in
theorem quasi_count :
    Nat.card (fixedPoints C b (bvCols xs (Counting.root b))) =
      twists xs b * goodCount xs b C.gradingSignature :=
  (Nat.card_congr (quasiBijection hb hi hq)).symm.trans (card_labels hi _)

end BMSZ.Homogeneous
