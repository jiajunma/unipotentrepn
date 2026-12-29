import CombUnipotent.Homogeneous.PaintCharacters
import CombUnipotent.Homogeneous.PaintZeroStep

/-! # The marked recursion for every nonempty input of (4.22) -/

noncomputable section
namespace BMSZ.Homogeneous
open Orbit Orbit.MYD _root_.ILS Analysis.SectionTen
open InductionStep _root_.ACResult _root_.Quaternionic DualPart
open scoped Classical

variable {xs : DualPart} {x : ℕ} {γ : RootType} {τ : PBP} {w : PPSet} {b : Analysis.Kind}

theorem symp_signature (h : OrbitInput xs .C) (t : ExtC xs) :
    SYD.sig (reduceC h t).diagram.unmark = t.2.sign := by
  have he : rowsOfC h t = (reduceC h t).diagram.unmark := by
    rw [rowsOfC,Function.comp_apply,evalC,foldC_eq]
  rw [← he]
  exact (fixed_C h).signature t

theorem orth_signature (h : OrbitInput xs .D) (t : ExtD xs) :
    SYD.sig (reduceD h t).diagram.unmark = t.2.signature := by
  have he : rowsOfD h t = (reduceD h t).diagram.unmark := by
    rw [rowsOfD,Function.comp_apply,evalD,foldD_eq]
  rw [← he]
  exact (fixed_D h).signature t

theorem paint_step (p : Paint (x :: xs)) : p.cycle = paintMap p p.tail.cycle := by
  rw [paintMap_apply]
  cases p with
  | plain τ w h ht =>
    by_cases hn : τ.depth = 0
    · exact empty_ordinary_step h ht hn
    rw [Paint.cycle,τ.isDescent_descended.linear_cycle_step hn,Ordinary.linear]
    rfl
  | symp h t =>
    change markedC h t = starLift .Cstar t.2.sign (markedD h.tail (Star.descendC' h t))
    rw [markedC,linearC_eq,foldC_eq]
    unfold markedD
    rw [linearD_eq,foldD_eq,Star.tailC]
    exact (starLift_tail rfl (reduceC h t).diagram_typed (symp_signature h t)).symm
  | orth h t =>
    change markedD h t = starLift .Dstar t.2.signature (markedC h.tail (descendExtD h t))
    rw [markedD,linearD_eq,foldD_eq]
    unfold markedC
    rw [linearC_eq,foldC_eq,Star.tailD]
    exact (starLift_tail rfl (reduceD h t).diagram_typed (orth_signature h t)).symm

end BMSZ.Homogeneous
