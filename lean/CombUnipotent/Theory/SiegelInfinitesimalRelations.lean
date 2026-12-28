import CombUnipotent.Theory.SiegelInfinitesimalOperator

/-! # Lie brackets for both compact actions -/

noncomputable section

namespace BMSZ.Theory.SiegelInfinitesimal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

theorem standard (h : m = SiegelBasis.degree b n) :
    (SiegelBasis.form h).Jᴴ = (SiegelBasis.form h).T := by
  ext i j
  simp [SiegelBasis.form,SiegelBasis.matrix,SiegelBasis.fixed]

theorem skew (s : Bool) (hx : Q.sharp X = -X) (hy : Q.sharp Y = -Y) :
    Q.sharp (bracket s X Y) = -bracket s X Y := by
  cases s
  · exact SiegelJet.skew hy hx
  exact SiegelJet.skew hx hy

theorem D.bracket (hu : Q.Jᴴ = Q.T) (s : Bool) (hf : f ∈ Holomorphic Q)
    (hx : Q.sharp X = -X) (hy : Q.sharp Y = -Y) :
    D Q s X (D Q s Y f) - D Q s Y (D Q s X f) =
      D Q s (bracket s X Y) f := by
  have h := computes hf
  ext A
  rw [Pi.sub_apply,← (applies hu s hx (applies hu s hy h)).eqn,
    ← (applies hu s hy (applies hu s hx h)).eqn,lie _ _ _ _ h.smooth,
    (applies hu s (skew s hx hy) h).eqn]

theorem D.commute (hu : Q.Jᴴ = Q.T) (hf : f ∈ Holomorphic Q)
    (hx : Q.sharp X = -X) (hy : Q.sharp Y = -Y) :
    D Q true X (D Q false Y f) = D Q false Y (D Q true X f) := by
  have h := computes hf
  ext A
  rw [← (applies hu true hx (applies hu false hy h)).eqn,
    ← (applies hu false hy (applies hu true hx h)).eqn,SiegelInfinitesimal.commute _ _ _ h.smooth]

theorem D.identity (Q : Form (Fin m) b) (X : Mat m) (f : H Q → ℂ) :
    D Q true X f 1 = D Q false X f 1 := by
  change δ true X _ 1 = δ false X _ 1
  simp [δ,motion]

theorem D.derivative (s : Bool) (h : Real Q X) (hf : f ∈ Holomorphic Q) (A : H Q) :
    HasDerivAt (fun t ↦ f (path s h A t)) (D Q s X f A) 0 :=
  SiegelInfinitesimal.derivative s h A (computes hf)

end BMSZ.Theory.SiegelInfinitesimal
