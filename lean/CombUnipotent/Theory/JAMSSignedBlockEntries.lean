import CombUnipotent.Theory.JAMSMinorTransfer
import CombUnipotent.Theory.JAMSUnitaryBlockMode
import CombUnipotent.Theory.JAMSCompactWeight
import CombUnipotent.Theory.JAMSExtremalWeight

/-! # Compact block entries and the nonzero mode of the actual action -/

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

theorem adjoint_of_two_skews {V : Type} [AddCommGroup V] [Module ℂ V] (B : Positive.Form V) (a b :
    Module.End ℂ V) (x y : V) (hr : B ((a-b) x) y + B x ((a-b) y) = 0) (hi : B ((Complex.I • (a+b))
    x) y + B x ((Complex.I • (a+b)) y) = 0) :
    B (a x) y = B x (b y) := by
  simp only [LinearMap.sub_apply, map_sub] at hr
  simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smulₛₗ, map_smul, map_add, smul_eq_mul, Complex.conj_I] at hi
  have h : B (a x) y + B (b x) y = B x (a y) + B x (b y) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination -hi
  linear_combination (1 / 2 : ℂ) * hr + (1 / 2 : ℂ) * h

theorem dual_weight_of_form {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {B :
    Positive.Form V} {D : Module.End ℂ V} {r : ℝ} (hC : Continuous (fun z : V × V ↦ B z.1 z.2)) (hw
    : ∀ x y, B x (D y) = (r:ℂ) * B x y) (x : V) (hx : ∃ y, B x y ≠ 0) :
    DualWeight D r := by
  have hpair : Continuous (fun y : V => (x, y)) := continuous_const.prodMk continuous_id
  have hBx : Continuous (fun y : V => B x y) := hC.comp hpair
  refine ⟨(⟨B x, hBx⟩ : V →L[ℂ] ℂ), ?_, ?_⟩
  · exact hx
  · exact hw x

theorem signed_block_indices (z : Signs) :
    Function.Injective (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) ∧
      Function.Injective (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) ∧ ∀
      i j, (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) i ≠ (fun i : Fin
      z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) j := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    exact Sum.inl.inj (finSumFinEquiv.injective h)
  · intro i j h
    exact Sum.inr.inj (finSumFinEquiv.injective h)
  · intro i j h
    have h' := finSumFinEquiv.injective h
    simp at h'

theorem signed_compact_skew {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) {B
    : Positive.Form X.V} (hC : Continuous (fun u : X.V × X.V ↦ B u.1 u.2)) (hp : ∀ x,
    Positive.Nonnegative (B x x)) (hi : ∀ k x y, B (X.act (includeCompact (cv,z) k) x) (X.act
    (includeCompact (cv,z) k) y) = B x y) (A : Signature.Sq (cv,z)) (ha : Matrix.conjTranspose A =
    -A) (hm : metric (cv,z) * A = A * metric (cv,z)) (x y : X.V) :
    B ((signedAction X d A) x) y + B x ((signedAction X d A) y) = 0 := by
  letI : CompactSpace ↥(compactPart (cv, z)) := compact_part_compact (cv, z)
  obtain ⟨c, _, hk, hw, _, _⟩ := compact_signed_line hd A ha hm
  refine compact_weak_skew X (includeCompact (cv, z)) hC hp hi hw ?_ x y
  intro t
  obtain ⟨k, h⟩ := hk t
  refine ⟨k, ?_⟩
  intro v
  change X.act (c t) v = _
  rw [h]

theorem signed_diagonal_sum {z : Signs} {V : Type} [AddCommGroup V] [Module ℂ V] (E : Fin (z.1+z.2)
    → Fin (z.1+z.2) → Module.End ℂ V) :
    blockSum E (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) + blockSum E
      (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) = ∑ i, E i i := by
  have h := Equiv.sum_comp (finSumFinEquiv : Fin z.1 ⊕ Fin z.2 ≃ Fin (z.1 + z.2)) (fun i ↦ E i i)
  rw [Fintype.sum_sum_type] at h
  exact h

theorem signed_diagonal_zero {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hn : 3 ≤ z.1+z.2) (hk : Family.Killed
    (linearValues [z.1+z.2-1,1]) d) :
    (∑ i, d (generator i i)) = 0 := by
  refine Highest.diagonal_zero (xs := [z.1 + z.2 - 1, 1]) ?_ hk
  simp only [List.sum_cons, List.sum_nil, add_zero]
  omega

theorem signed_dual_mode {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) :
    (∀ (k : compactPart (cv,z)) x, X.act (includeCompact (cv,z) k) (firstTrace X d x) =
      firstTrace X d (X.act (includeCompact (cv,z) k) x)) ∧ ∃ r : ℝ, DualWeight (firstTrace X d)
      r := by
  letI : PolynormableSpace ℂ X.V := hc.1
  letI : FirstCountableTopology X.V := hc.2.1
  obtain ⟨hm, n, l, hl, hw⟩ :=
    unitary_block_mode ‹Nontrivial X.V› hc.2.2.1 hc.2.2.2.1 hd
  refine ⟨hm, (n : ℝ) / 2, l, hl, ?_⟩
  intro x
  rw [hw]
  push_cast <;> ring

theorem signed_imaginary_entry_matrix {cv : Bool} {z : Signs} (i j : Signature.Axis (cv,z)) (hij :
    Covariant.sign i = Covariant.sign j) :
    metric (cv,z) * (Complex.I • (Matrix.single i j 1 + Matrix.single j i 1)) = (Complex.I •
      (Matrix.single i j 1 + Matrix.single j i 1)) * metric (cv,z) := by
  have h₁ : metric (cv, z) * Matrix.single i j 1 = Matrix.single i j 1 * metric (cv, z) :=
    signed_single_commute Covariant.sign i j hij
  have h₂ : metric (cv, z) * Matrix.single j i 1 = Matrix.single j i 1 * metric (cv, z) :=
    signed_single_commute Covariant.sign j i hij.symm
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h₁, h₂]

theorem signed_left_adjoints {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {B : Positive.Form X.V} (h : (∀ i j :
    Signature.Axis (cv,z), Covariant.sign i = Covariant.sign j → ∀ x y, B (d (generator
    (finSumFinEquiv i) (finSumFinEquiv j)) x) y = B x (d (generator (finSumFinEquiv j)
    (finSumFinEquiv i)) y))) :
    BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i :
      Fin z.1 ⊕ Fin z.2)) B := by
  intro i j x y
  exact h (Sum.inl i) (Sum.inl j) rfl x y

theorem signed_real_entry_matrix {cv : Bool} {z : Signs} (i j : Signature.Axis (cv,z)) (hij :
    Covariant.sign i = Covariant.sign j) :
    metric (cv,z) * (Matrix.single i j 1 - Matrix.single j i 1) = (Matrix.single i j 1 -
      Matrix.single j i 1) * metric (cv,z) := by
  have h₁ : metric (cv, z) * Matrix.single i j 1 = Matrix.single i j 1 * metric (cv, z) :=
    signed_single_commute Covariant.sign i j hij
  have h₂ : metric (cv, z) * Matrix.single j i 1 = Matrix.single j i 1 * metric (cv, z) :=
    signed_single_commute Covariant.sign j i hij.symm
  rw [mul_sub, sub_mul, h₁, h₂]

theorem signed_right_adjoints {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {B : Positive.Form X.V} (h : (∀ i j :
    Signature.Axis (cv,z), Covariant.sign i = Covariant.sign j → ∀ x y, B (d (generator
    (finSumFinEquiv i) (finSumFinEquiv j)) x) y = B x (d (generator (finSumFinEquiv j)
    (finSumFinEquiv i)) y))) :
    BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i :
      Fin z.1 ⊕ Fin z.2)) B := by
  intro i j x y
  exact h (Sum.inr i) (Sum.inr j) rfl x y

theorem signed_trace_value {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} :
    blockSum (fun i j ↦ d (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin
      z.1 ⊕ Fin z.2)) = firstTrace X d := by rfl

end BMSZ.Theory.Paper.JAMS
