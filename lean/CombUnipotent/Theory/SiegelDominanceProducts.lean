import CombUnipotent.Theory.SiegelDominanceEntries

/-! # Integral diagonal pieces are closed under multiplication -/

noncomputable section

namespace BMSZ.Theory.SiegelDominance
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

theorem product {R} (hf : Extends f P) (hg : Extends g R) :
    Extends (f * g) (P * R) :=
  ⟨hf.smooth.mul hg.smooth,fun Y ↦ by rw [Pi.mul_apply,hf.eqn,hg.eqn]; rfl⟩

theorem leibniz (hu : Q.Jᴴ = Q.T) (hf : f ∈ Holomorphic Q) (hg : g ∈ Holomorphic Q)
    (hx : Q.sharp X = -X) :
    D Q s X (f*g) = f * D Q s X g + g * D Q s X f := by
  have hp := computes hf
  have hr := computes hg
  ext Y
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,← (applies hu s hx hp).eqn,
    ← (applies hu s hx hr).eqn,← (applies hu s hx (product hp hr)).eqn]
  unfold δ
  erw [fderiv_mul (hp.smooth.differentiable (by simp) Y.val)
    (hr.smooth.differentiable (by simp) Y.val),hp.eqn,hr.eqn]
  rfl

theorem Pure.mul (hu : Q.Jᴴ = Q.T) (hf : Pure k f) (hg : Pure k g) :
    Pure k (f*g) := by
  obtain ⟨u,a,ha⟩ := hf
  obtain ⟨v,c,hc⟩ := hg
  refine ⟨(product (computes u) (computes v)).mem,a+c,?_⟩
  rw [diag] at ha hc ⊢
  rw [leibniz hu u v (Q.skew k k),hc,ha,Int.cast_add,add_smul,
    mul_smul_comm,mul_smul_comm,mul_comm g f,add_comm]

theorem Pieces.mul (hu : Q.Jᴴ = Q.T) (hf : Pieces k f) (hg : Pieces k g) :
    Pieces k (f*g) := by
  induction hf with
  | single hf =>
    induction hg with
    | single hg => exact single (hf.mul hu hg)
    | add _ _ ha hb => rw [mul_add]; exact .add ha hb
  | add _ _ ha hb => rw [add_mul]; exact .add ha hb

theorem split (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : Expression f) (k : Fin m) :
    Pieces k f := by
  induction hf with
  | const c => exact .single (Pure.constant hu k c)
  | entry i j => exact .single (Pure.coordinate hu p k i j)
  | add _ _ ha hb => exact .add ha hb
  | mul _ _ ha hb => exact ha.mul hu hb

end BMSZ.Theory.SiegelDominance
