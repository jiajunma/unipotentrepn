import CombUnipotent.Analysis.QuaternionDoubled

/-! # Restricting the sixteen phase coordinates to either Witt plane -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

abbrev i₁ : Fin 8 → Fin 16 := Fin.castAdd 8
abbrev i₂ : Fin 8 → Fin 16 := Fin.natAdd 8

def slice (j : Fin 8 → Fin 16) (x : Point 16) : Point 8 := ⟨x.q ∘ j,x.p ∘ j,x.z⟩

theorem slice₁ (q p : Blocks) (z : ℝ) :
    slice i₁ (point q p z) = QuaternionAxes.axis q.1 p.1 z :=
  Point.ext (funext (first q)) (funext (first p)) rfl

theorem slice₂ (q p : Blocks) (z : ℝ) :
    slice i₂ (point q p z) = QuaternionAxes.axis q.2 p.2 z :=
  Point.ext (funext (last q)) (funext (last p)) rfl

theorem slice_ext {x y : Point 16} (h : slice i₁ x = slice i₁ y)
    (h' : slice i₂ x = slice i₂ y) : x = y := by
  refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) (congrArg (fun a : Point 8 ↦ a.z) h)
  · cases i using Fin.addCases (m := 8) (n := 8) with
    | left i => exact congrFun (congrArg Point.q h) i
    | right i => exact congrFun (congrArg Point.q h') i
  · cases i using Fin.addCases (m := 8) (n := 8) with
    | left i => exact congrFun (congrArg Point.p h) i
    | right i => exact congrFun (congrArg Point.p h') i

def Duplicates (T : Implementer 8) (S : Implementer 16) : Prop :=
  (∀ x, slice i₁ (S.sym x) = T.sym (slice i₁ x)) ∧
  (∀ x, slice i₂ (S.sym x) = T.sym (slice i₂ x))

theorem Duplicates.trans {S T : Implementer 8} {S' T' : Implementer 16}
    (hS : Duplicates S S') (hT : Duplicates T T') :
    Duplicates (S.trans T) (S'.trans T') := by
  constructor <;> intro x <;>
    simp only [Implementer.trans,MulEquiv.trans_apply,hS.1,hS.2,hT.1,hT.2]

theorem double_turn (s : Fin 8 → Prop) [DecidablePred s] :
    ∃ S : Implementer 16, S.UnitaryFrame ∧ Duplicates (Partial.rot s) S := by
  classical
  let d : Fin 16 → Prop := Fin.append s s
  refine ⟨Partial.rot d,Partial.unitary _,?_,?_⟩
  all_goals
    intro x
    refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  all_goals
    simp only [slice,Function.comp_apply,i₁,i₂,Partial.rot_q,Partial.rot_p,d,
      Fin.append_left,Fin.append_right]


end BMSZ.Analysis.Principal.Model.Doubled
