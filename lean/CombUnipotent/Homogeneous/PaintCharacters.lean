import CombUnipotent.Homogeneous.PaintDescent

/-! # Where determinant characters occur in (4.22) -/

noncomputable section
namespace BMSZ.Homogeneous
open Orbit Orbit.MYD _root_.ILS Analysis.SectionTen
open InductionStep _root_.ACResult _root_.Quaternionic DualPart
open scoped Classical

variable {xs : DualPart} {x : ℕ} {γ : RootType} {τ : PBP} {w : PPSet} {b : Analysis.Kind}

def beforeLift : Paint xs → Bool
  | .plain τ w _ _ => Ordinary.pre τ.γ w
  | _ => false

def afterLift : Paint xs → Bool
  | .plain τ _ _ _ => Ordinary.post τ.γ τ.epsilon
  | _ => false

theorem before_type (p : Paint xs) (he : beforeLift p = true) :
    p.kind.dual = .B ∨ p.kind.dual = .D := by
  cases p with
  | plain τ w _ _ =>
    rw [Paint.kind]
    rcases (of_decide_eq_true he).1 with h|h <;> rw [h] <;> simp [ordinary,Analysis.Kind.dual]
  | symp | orth => contradiction

theorem after_type (p : Paint xs) (he : afterLift p = true) :
    p.kind = .B ∨ p.kind = .D := by
  cases p with
  | plain τ w _ _ =>
    rw [Paint.kind]
    rcases (of_decide_eq_true he).1 with h|h|h <;> rw [h] <;> simp [ordinary]
  | symp | orth => contradiction

/-- Source determinant, marked theta map, negative-grade determinant. -/
def paintMap (p : Paint xs) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  (outputMap (afterLift p)).comp ((liftMap p.kind p.sign).comp (inputMap (beforeLift p)))

theorem paintMap_apply (p : Paint xs) (v : MarkedCycle) :
    paintMap p v = outputMap (afterLift p) (liftMap p.kind p.sign
      (Analysis.SectionTen.source v (beforeLift p))) := by
  rw [paintMap,LinearMap.comp_apply,LinearMap.comp_apply,input_eq]

end BMSZ.Homogeneous
