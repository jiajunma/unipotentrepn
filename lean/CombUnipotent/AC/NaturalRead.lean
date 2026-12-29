import CombUnipotent.Analysis.IntegralFockCompact
import CombUnipotent.AC.NaturalShift
import CombUnipotent.AC.LaurentEquiv

/-! # Reduction at a fixed integer offset -/

noncomputable section
namespace BMSZ.AC.Filtered.Natural
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V X Y : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (F : Layers V X) (hf : ∀ x, ∃ n, x ∈ F.space n) (j : ℤ)

abbrev atOffset := (levels F hf).delay j

def readout : (atOffset F hf j).rees →ₗ[ℂ] F.Gr :=
  (symbols F hf j).toLinearMap.comp (atOffset F hf j).symbol

theorem readout_onto : Function.Surjective (readout F hf j) :=
  (symbols F hf j).surjective.comp (atOffset F hf j).symbol_onto

theorem readout_ker : (readout F hf j).ker = (atOffset F hf j).shift.range := by
  ext u
  rw [LinearMap.mem_ker,readout,LinearMap.comp_apply,LinearEquiv.coe_coe,
    map_eq_zero_iff _ (LinearEquiv.injective _),(atOffset F hf j).symbol_eq_zero]
  rfl

theorem readout_section (z : (atOffset F hf j).rees) :
    readout F hf j z = F.lower.mkQ (sections F hf j z) := rfl

/-- Reduce a single term. The level of the coefficient and the
Laurent index differ by the chosen offset. -/
theorem readout_term (n : ℕ) (x : F.space n)
    (u : (atOffset F hf j).rees)
    (hu : ∀ i, u.val i = if i = (n : ℤ)+j then x.val else 0) :
    readout F hf j u = F.term n x := by
  obtain ⟨z,hz,he⟩ := pure F hf j n x
  have : u = z := Subtype.ext <| funext fun i ↦ (hu i).trans (hz i).symm
  rw [this]
  exact he

variable {F} {f : Module.End ℂ X}

def constant (h : ∀ n, ∀ x ∈ F.space n, f x ∈ F.space n) :
    Operator (atOffset F hf j) 0 where
  op := f
  raises m x hx := by rw [add_zero]; exact h (m-j).toNat x hx

def linearMove (h : ∀ n, ∀ x ∈ F.space n, f x ∈ F.space n) : Module.End ℂ F.Gr :=
  (show Symbols.Shift F F 0 f from fun n x hx ↦ by rw [zero_add]; exact h n x hx).graded

theorem linearMove_apply (h : ∀ n, ∀ x ∈ F.space n, f x ∈ F.space n) (z : F.Gr) :
    linearMove h z = Fock.move (T := F) f h z := by
  obtain ⟨u,rfl⟩ := F.lower.mkQ_surjective z
  rfl

theorem constant_reduce (h : ∀ n, ∀ x ∈ F.space n, f x ∈ F.space n)
    (z : (atOffset F hf j).rees) :
    readout F hf j ((constant hf j h).lift z) = linearMove h (readout F hf j z) := by
  rw [readout_section,readout_section,linearMove,Symbols.Shift.mk]
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext n
  change f (z.val ((n : ℤ)+j-0)) = f (z.val (((n-0 : ℕ) : ℤ)+j))
  simp

end BMSZ.AC.Filtered.Natural
