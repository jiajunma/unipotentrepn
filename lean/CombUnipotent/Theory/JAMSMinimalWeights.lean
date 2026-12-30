import CombUnipotent.Theory.JAMSMinimalDirections

/-! # A common weight and the two real lines of every mixed pair -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology
open BMSZ.Theory.UnitaryLift
open scoped Matrix
open BMSZ.Theory.Paper.JAMS.Highest

theorem minimal_both_skew {cv : Bool} {z : Signs} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q
    → Fin (z.1+z.2)} (hm : ∀ i j u, formSkew (cv,z) (mixedVelocity cv z (a i) (b j) u)) :
    ∀ l, formSkew (cv,z) ((fun l : Fin p × Fin q × Bool ↦ mixedVelocity cv z (a l.1) (b l.2.1)
      (if l.2.2 then Complex.I else 1)) l) := by
  intro l
  exact hm l.1 l.2.1 (if l.2.2 then Complex.I else 1)

theorem minimal_finite_weight {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [MeasurableSpace (Unitary cv z)]
    [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] {ι : Type} [Fintype ι] (A : ι → Signature.Sq (cv,z)) (hs : ∀ i,
    formSkew (cv,z) (A i)) (hf : ∀ (A : Signature.Sq (cv,z)) (h : ℝ → Unitary cv z),
    OpenCell.Compact.Direction h → (∀ t, Signature.projection (cv,z) (h t) = (realUnitExp (t •
    A)).val) → WeakFlow (fun t ↦ operators X (h t)) (signedAction X d A)) (k : ℕ) :
    ∃ w : Unitary cv z → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ (∀ r : ℝ, 0 < r → IsCompact {x | r ≤
      w x}) ∧ Integrable (fun x ↦ w x ^ 2 * BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ^
      (2*k)) μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, MassLine X w C (signedAction X d (A i)) := by
  obtain ⟨h, hc, ha, _, w, hw, hp, hk, hi, C, hC, hb⟩ := unitary_decay_weight_lift μ A hs k
  refine ⟨w, hw, hp, hk, hi, C, hC, ?_⟩
  intro i
  exact ⟨h i, hc i, hf (A i) (h i) (hc i) (ha i), hb.mono (fun t ht g ↦ ht i g)⟩

theorem minimal_imaginary_lines {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b :
    Fin q → Fin (z.1+z.2)} (w : Unitary cv z → ℝ) (C : ℝ) (hf : ∀ l, MassLine X w C (signedAction X
    d ((fun l : Fin p × Fin q × Bool ↦ mixedVelocity cv z (a l.1) (b l.2.1) (if l.2.2 then
    Complex.I else 1)) l))) (he : ∀ i j, signedAction X d (mixedVelocity cv z (a i) (b j)
    Complex.I) = Complex.I • (d (generator (a i) (b j)) - d (generator (b j) (a i)))) :
    ∀ i j, MassLine X w C (Complex.I • (d (generator (a i) (b j)) - d (generator (b j) (a i))))
      := by
  intro i j
  rw [← he i j]
  exact hf (i, j, true)

theorem minimal_opposite_order {z : Signs} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin
    (z.1+z.2)} (hop : ∀ i j, Covariant.sign (finSumFinEquiv.symm (a i) : Fin z.1 ⊕ Fin z.2) =
    -Covariant.sign (finSumFinEquiv.symm (b j) : Fin z.1 ⊕ Fin z.2)) :
    ∀ j i, Covariant.sign (finSumFinEquiv.symm (b j) : Fin z.1 ⊕ Fin z.2) = -Covariant.sign
      (finSumFinEquiv.symm (a i) : Fin z.1 ⊕ Fin z.2) := by
  intro j i
  rw [hop i j, neg_neg]

theorem minimal_real_lines {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin
    (z.1+z.2)} (w : Unitary cv z → ℝ) (C : ℝ) (hf : ∀ l, MassLine X w C (signedAction X d ((fun l :
    Fin p × Fin q × Bool ↦ mixedVelocity cv z (a l.1) (b l.2.1) (if l.2.2 then Complex.I else 1))
    l))) (he : ∀ i j, signedAction X d (mixedVelocity cv z (a i) (b j) 1) = d (generator (a i) (b
    j)) + d (generator (b j) (a i))) :
    ∀ i j, MassLine X w C (d (generator (a i) (b j)) + d (generator (b j) (a i))) := by
  intro i j
  rw [← he i j]
  exact hf (i, j, false)

end BMSZ.Theory.Paper.JAMS
