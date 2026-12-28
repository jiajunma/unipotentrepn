import CombUnipotent.Theory.SiegelPropagationEquation

/-! # Vanishing propagates along real compact curves -/

noncomputable section

namespace BMSZ.Theory.SiegelPropagation
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

theorem all_times (h : Real Q X) (hf : f ∈ Holomorphic Q) (Y : H Q) (t : ℝ) :
    HasDerivAt (fun s ↦ f (Y * h.curve s)) (D Q true X f (Y * h.curve t)) t := by
  have hd := D.derivative true h hf (Y * h.curve t)
  have hs := (hasDerivAt_id' t).sub_const t
  have ht := (show HasDerivAt (fun s ↦ f (Y * h.curve t * h.curve s))
    (D Q true X f (Y * h.curve t)) ((fun u : ℝ ↦ u - t) t) by dsimp; rw [sub_self]; exact hd).scomp t (h := fun u : ℝ ↦ u-t) hs
  have he (s : ℝ) : t + (s-t) = s := by abel
  simpa only [Function.comp_def,mul_assoc,← h.add,he,one_smul] using ht

variable {V : Submodule ℂ (H Q → ℂ)}

def Vanishes (V : Submodule ℂ (H Q → ℂ)) (Y : H Q) := ∀ f ∈ V, f Y = 0

theorem step [FiniteDimensional ℂ V] (d : Differential true V) (e : V ≤ Holomorphic Q)
    {Y : H Q} (h : Vanishes V Y) (hx : Real Q X) (t : ℝ) :
    Vanishes V (Y * hx.curve t) := by
  let u : ℝ → Dual ℂ V := fun s ↦ (LinearMap.proj (Y * hx.curve s)).comp V.subtype
  let T : End ℂ V := (D Q true X).restrict (d X hx.skew)
  intro f hf
  refine dual T u (fun s v ↦ all_times hx (e v.prop) Y s) ?_ t ⟨f,hf⟩
  intro v
  change v.val (Y * hx.curve 0) = 0
  rw [hx.zero,mul_one]
  exact h _ v.prop


def curved (Q : Form (Fin m) b) : Set (H Q) :=
  {Y | ∃ (X : Mat m) (h : Real Q X) (t : ℝ), h.curve t = Y}

def Generated (Q : Form (Fin m) b) : Prop :=
  ∀ Y, Y ∈ Submonoid.closure (curved Q)

theorem propagate [FiniteDimensional ℂ V] (d : Differential true V)
    (e : V ≤ Holomorphic Q) (g : Generated Q) (h : Vanishes V 1) : V = ⊥ := by
  suffices hs : ∀ Y, Vanishes V Y by
    apply eq_bot_iff.mpr
    intro f hf
    exact (Submodule.mem_bot ℂ).mpr (funext fun Y ↦ hs Y f hf)
  intro Y
  have hy : ∀ A, Vanishes V A → Vanishes V (A*Y) := by
    induction g Y using Submonoid.closure_induction with
    | mem Z hz =>
      obtain ⟨X,hx,t,rfl⟩ := hz
      exact fun _ hh ↦ step d e hh hx t
    | one => exact fun A hh ↦ by rwa [mul_one]
    | mul A B _ _ ha hb =>
      intro C hc
      rw [← mul_assoc]
      exact hb _ (ha C hc)
  simpa only [one_mul] using hy 1 h

end BMSZ.Theory.SiegelPropagation
