import CombUnipotent.Theory.JAMSSignedOperators

/-! # Extremal descent with invariant forms at all dual weights -/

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

theorem extremal_form_from_modes {p q n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] {E : Fin n → Fin n → Module.End ℂ V} {a : Fin p → Fin n} {b : Fin q → Fin
    n} (hn : 3 ≤ p + q) (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠
    b j) (ht : blockSum E b = -blockSum E a) (he : Relations E) (hc : ∀ i j, Continuous (E i j))
    (hm : Minors (unshift E)) (P : Positive.Form V → Prop) (hf : ∀ r, DualWeight (blockSum E a) r →
    ∃ B : Positive.Form V, Continuous (fun z : V × V ↦ B z.1 z.2) ∧ (∀ x, Positive.Nonnegative (B x
    x)) ∧ (∃ x, 0 < (B x x).re) ∧ P B ∧ BlockAdjoints E a B ∧ BlockAdjoints E b B ∧ ∀ x y, B x
    (blockSum E a y) = (r:ℂ)* B x y) (hw : ∃ r, DualWeight (blockSum E a) r) :
    ∃ B : Positive.Form V, Continuous (fun z : V × V ↦ B z.1 z.2) ∧ (∀ x, Positive.Nonnegative
      (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧ P B ∧ BlockAdjoints E a B ∧ BlockAdjoints E b B ∧ (((∀
      x y, B x (blockSum E a y) = ((((max p q : ℕ) : ℝ) / 2 : ℝ) : ℂ) * B x y) ∧ (∀ i j x y, B x
      (E (a i) (b j) y) = 0)) ∨ ((∀ x y, B x (blockSum E a y) = ((-(((max p q : ℕ) : ℝ) / 2 : ℝ)
      : ℝ) : ℂ) * B x y) ∧ (∀ x y, B x (blockSum E b y) = ((((max q p : ℕ) : ℝ) / 2 : ℝ) : ℂ) *
      B x y) ∧ (∀ i j x y, B x (E (b i) (a j) y) = 0))) := by
  have hform : ∀ r, DualWeight (blockSum E a) r → ∃ B : Positive.Form V,
      (∀ x, Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧
      BlockAdjoints E a B ∧ BlockAdjoints E b B ∧
      ∀ x y, B x (blockSum E a y) = (r:ℂ)*B x y := by
    intro r hr
    obtain ⟨B,_,hp,hx,_,hA,hB,hwt⟩ := hf r hr
    exact ⟨B,hp,hx,hA,hB,hwt⟩
  have hg := form_gap_of_dual_weights hn ha hb ht hm hform
  rcases dual_extremal_sign hn ha hb hab ht he hc hm hform hw with h | h
  · obtain ⟨B,hC,hp,hx,hP,hA,hB,hwt⟩ := hf _ h
    exact ⟨B,hC,hp,hx,hP,hA,hB,Or.inl ⟨hwt,form_endpoint_vanishes hn ha hab he hc hg hC hwt⟩⟩
  · obtain ⟨B,hC,hp,hx,hP,hA,hB,hwt⟩ := hf _ h
    have hv := form_negative_to_opposite ht hwt
    have hn' : 3 ≤ q+p := by omega
    have hr := form_endpoint_vanishes hn' hb (fun i j ↦ (hab j i).symm) he hc
      (reverse_gap ht hg) hC hv
    exact ⟨B,hC,hp,hx,hP,hA,hB,Or.inr ⟨hwt,hv,hr⟩⟩

theorem signed_differential_continuous {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) :
    ∀ i j, Continuous (d (generator i j)) := by
  exact signed_entries_continuous (X := X) (d := d)
    (signed_matrix_continuous hd (signed_weak_operator hc))

theorem signed_dual_forms {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) :
    (∀ r : ℝ, DualWeight (firstTrace X d) r → ∃ B : Positive.Form X.V, Continuous (fun p : X.V ×
      X.V ↦ B p.1 p.2) ∧ (∀ x, Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧ (∀ k x y,
      B (X.act (includeCompact (cv,z) k) x) (X.act (includeCompact (cv,z) k) y) = B x y) ∧
      BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i :
      Fin z.1 ⊕ Fin z.2)) B ∧ BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.2 ↦
      finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) B ∧ ∀ x y, B x (firstTrace X d y) = (r:ℂ)
      * B x y) ∧ ∃ r, DualWeight (firstTrace X d) r := by
  refine signed_mode_supply hc hd ?_
  intro B hC hp hi
  exact signed_compact_adjoints (X := X) (d := d) (B := B) (signed_same_sign_adjoints hd hC hp hi)

theorem signed_trace_inputs {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hn : 3 ≤ z.1+z.2) (hk :
    Family.Killed (linearValues [z.1+z.2-1,1]) d) :
    Function.Injective (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) ∧
      Function.Injective (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) ∧ (∀
      i j, (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) i ≠ (fun i : Fin
      z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) j) ∧ Relations (fun i j ↦ d
      (generator i j)) ∧ Minors (unshift (fun i j ↦ d (generator i j))) ∧ blockSum (fun i j ↦ d
      (generator i j)) (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) =
      -blockSum (fun i j ↦ d (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin
      z.1 ⊕ Fin z.2)) := by
  obtain ⟨ha, hb, hab⟩ := signed_block_indices z
  exact ⟨ha, hb, hab, signed_minor_data (X := X) hn hk⟩

end BMSZ.Theory.Paper.JAMS
