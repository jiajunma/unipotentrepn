import CombUnipotent.Theory.JAMSSignedDescent

/-! # The initial form and its orientation for a signed action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.Theory.Paper.JAMS.Highest
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open Filter Topology

theorem signed_initial_form {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hc : TypeACW
    unitaryMatrix X d) (hd : Differentiates unitaryMatrix X d) (hn : 3 ≤ z.1+z.2) (hk :
    Family.Killed (linearValues [z.1+z.2-1,1]) d) :
    (∀ i j, Continuous (d (generator i j))) ∧ Relations (fun i j ↦ d (generator i j)) ∧ Minors
      (unshift (fun i j ↦ d (generator i j))) ∧ blockSum (fun i j ↦ d (generator i j)) (fun i :
      Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) = -blockSum (fun i j ↦ d
      (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) ∧ ∃ B
      : Positive.Form X.V, Continuous (fun z : X.V × X.V ↦ B z.1 z.2) ∧ (∀ x,
      Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧ (∀ k x y, B (X.act (includeCompact
      (cv,z) k) x) (X.act (includeCompact (cv,z) k) y) = B x y) ∧ BlockAdjoints (fun i j ↦ d
      (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) B ∧
      BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i :
      Fin z.1 ⊕ Fin z.2)) B ∧ (((∀ x y, B x (blockSum (fun i j ↦ d (generator i j)) (fun i : Fin
      z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) y) = ((((max z.1 z.2 : ℕ) : ℝ) / 2 :
      ℝ) : ℂ) * B x y) ∧ (∀ i j x y, B x ((fun i j ↦ d (generator i j)) ((fun i : Fin z.1 ↦
      finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) i) ((fun i : Fin z.2 ↦ finSumFinEquiv
      (Sum.inr i : Fin z.1 ⊕ Fin z.2)) j) y) = 0)) ∨ ((∀ x y, B x (blockSum (fun i j ↦ d
      (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) y) =
      ((-(((max z.1 z.2 : ℕ) : ℝ) / 2 : ℝ) : ℝ) : ℂ) * B x y) ∧ (∀ x y, B x (blockSum (fun i j ↦
      d (generator i j)) (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) y) =
      ((((max z.2 z.1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y) ∧ (∀ i j x y, B x ((fun i j ↦ d
      (generator i j)) ((fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) i)
      ((fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) j) y) = 0))) := by
  have hec := signed_differential_continuous hc hd
  obtain ⟨ha,hb,hab,he,hm,ht⟩ := signed_trace_inputs (X:=X) hn hk
  obtain ⟨hf,hw⟩ := signed_dual_forms hc hd
  refine ⟨hec,he,hm,ht,?_⟩
  apply extremal_form_from_modes hn ha hb hab ht he hec hm
    (fun B ↦ ∀ k x y, B (X.act (includeCompact (cv,z) k) x)
      (X.act (includeCompact (cv,z) k) y) = B x y)
  · rw [signed_trace_value (X:=X) (d:=d)]
    exact hf
  · rw [signed_trace_value (X:=X) (d:=d)]
    exact hw

end BMSZ.Theory.Paper.JAMS
