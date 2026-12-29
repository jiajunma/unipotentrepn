import CombUnipotent.Homogeneous.Proposition413

/-! # Recovering the invariants on the original fixed-form labels -/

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

variable (u : ExtendedAt xs b C.gradingSignature) {f : Fin 2}
  (ho : b = .B ∨ b = .D ∧ xs ≠ []) (hd : b = .C ∨ b = .M ∨ b = .Dstar)

theorem orthogonal_labels (h :
    extCycle hb hi (double_permitted ho e) t = extCycle hb hi (double_permitted ho f) u) :
    e = f ∧ paintEpsilon (extPaint hi t) = paintEpsilon (extPaint hi u) :=
  proposition_4_12 hb _ _ _ _ ho h

include hd in
theorem descended_labels (h :
    extCycle hb hi (zero_permitted xs b) t = extCycle hb hi (zero_permitted xs b) u) :
    (descendedPaint (extPaint hi t)).sign = (descendedPaint (extPaint hi u)).sign ∧
      (b = .C ∨ b = .M → selectionBit (extPaint hi t) = selectionBit (extPaint hi u)) :=
  proposition_4_13 hb _ _ _ _ hd h

include ho in
theorem labelClass_recovery (h : labelClass hb hi a = labelClass hb hi d) :
    a.2 = d.2 ∧ paintEpsilon (extPaint hi a.1) = paintEpsilon (extPaint hi d.1) := by
  rw [labelClass_ext,labelClass_ext] at h
  have hs := orthogonal_labels hb hi a.1 d.1 ho (e := Theory.GoodIntegral.twist _ a)
    (f := Theory.GoodIntegral.twist _ d) h
  have he := congrArg Fin.val hs.1
  exact ⟨Fin.ext he,hs.2⟩

include hd in
omit [FiniteDimensional ℂ V] in
theorem twist_trivial : Theory.GoodIntegral.twist _ a = 0 := by
  have h : twists xs b = 1 := by rcases hd with rfl|rfl|rfl <;> simp [twists]
  have hl := twist_permitted a
  rw [h] at hl
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl))

include hd in
theorem labelClass_descended (h : labelClass hb hi a = labelClass hb hi d) :
    (descendedPaint (extPaint hi a.1)).sign = (descendedPaint (extPaint hi d.1)).sign ∧
      (b = .C ∨ b = .M → selectionBit (extPaint hi a.1) = selectionBit (extPaint hi d.1)) := by
  apply descended_labels hb hi _ _ hd
  rw [labelClass_ext,labelClass_ext,extCycle,extCycle,cycleAt_eq_iff,
    twist_trivial a hd,twist_trivial d hd] at h
  rw [extCycle,extCycle,cycleAt_eq_iff]
  exact h

end BMSZ.Homogeneous
