import CombUnipotent.AC.NaturalRead

/-! # Reduction of a degree-one operator on the same Laurent module -/

noncomputable section
namespace BMSZ.AC.Filtered.Natural
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (F : Layers V X) (hf : ∀ x, ∃ n, x ∈ F.space n) (j : ℤ)

variable {F} {f : Module.End ℂ X}

def rising (h : Symbols.Shift F F 1 f) : Operator (atOffset F hf j) 1 where
  op := f
  raises m x hx := by
    change f x ∈ (levels F hf).piece (m+1-j)
    rw [show m+1-j = m-j+1 by omega]
    exact (raising hf hf h).raises (m-j) x hx

theorem rising_reduce (h : Symbols.Shift F F 1 f)
    (z : (atOffset F hf j).rees) :
    readout F hf j ((rising hf j h).lift z) = h.graded (readout F hf j z) := by
  rw [readout_section,readout_section,h.mk]
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext n
  change f (z.val ((n : ℤ)+j-1)) = f (z.val (((n-1 : ℕ) : ℤ)+j))
  by_cases hn : n = 0
  · rw [cutoff F hf j z _ (by omega),cutoff F hf j z _ (by omega)]
  exact congrArg (fun m ↦ f (z.val m)) (by omega)

variable (F) in
theorem raises_act (v : Coordinate V) : Symbols.Shift F F 1 (F.act v) := by
  intro n x hx
  rw [add_comm]
  exact F.step v n x hx

theorem act_reduce (v : Coordinate V) (z : (atOffset F hf j).rees) :
    readout F hf j ((rising hf j (raises_act F v)).lift z) =
      F.symbol v (readout F hf j z) := by
  rw [rising_reduce,readout_section,Symbols.Shift.mk,F.symbol_mk]
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    change F.act v ((sections F hf j z).val 0) = 0
    rw [F.degree_zero,map_zero]
  | succ n => rfl

end BMSZ.AC.Filtered.Natural
