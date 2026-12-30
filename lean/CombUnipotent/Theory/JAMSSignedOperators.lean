import CombUnipotent.Theory.JAMSSignedExtremes
import CombUnipotent.Theory.JAMSSignedVelocity

/-! # Continuous entries and compact adjoints on the given action -/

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

theorem signed_compact_adjoints {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} {B : Positive.Form X.V} (hA : (∀ i j :
    Signature.Axis (cv,z), Covariant.sign i = Covariant.sign j → ∀ x y, B (d (generator
    (finSumFinEquiv i) (finSumFinEquiv j)) x) y = B x (d (generator (finSumFinEquiv j)
    (finSumFinEquiv i)) y))) :
    BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i :
      Fin z.1 ⊕ Fin z.2)) B ∧ BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.2 ↦
      finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) B := by exact ⟨signed_left_adjoints (X := X) (d := d) (B := B) hA, signed_right_adjoints (X := X) (d := d) (B := B) hA⟩

theorem signed_matrix_continuous {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) (hw
    : ∀ (U : ℝ → X.V →L[ℂ] X.V) (H : Module.End ℂ X.V), WeakFlow U H → Continuous H) :
    ∀ A : Mat (z.1+z.2), Continuous (matrixAction X d A) := by
  exact matrix_continuous_of_span (X := X) (d := d) (Family.unitary_spans cv z) (matrix_continuous_on_direction hd hw)

theorem signed_minor_data {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hn : 3 ≤ z.1+z.2) (hk : Family.Killed
    (linearValues [z.1+z.2-1,1]) d) :
    Relations (fun i j ↦ d (generator i j)) ∧ Minors (unshift (fun i j ↦ d (generator i j))) ∧
      blockSum (fun i j ↦ d (generator i j)) (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin
      z.1 ⊕ Fin z.2)) = -blockSum (fun i j ↦ d (generator i j)) (fun i : Fin z.1 ↦
      finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) := by
  refine ⟨Highest.generator_relations d, killed_minor (by omega) hk, ?_⟩
  rw [signed_trace_value (X := X) (d := d)]
  exact signed_opposite_trace (X := X) hn hk

theorem signed_mode_supply {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d : Family.linear.U
    (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} [Nontrivial X.V] (hc : TypeACW unitaryMatrix X d) (hd :
    Differentiates unitaryMatrix X d) (hB : ∀ B : Positive.Form X.V, Continuous (fun p : X.V × X.V
    ↦ B p.1 p.2) → (∀ x, Positive.Nonnegative (B x x)) → (∀ k x y, B (X.act (includeCompact (cv,z)
    k) x) (X.act (includeCompact (cv,z) k) y) = B x y) → BlockAdjoints (fun i j ↦ d (generator i
    j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i : Fin z.1 ⊕ Fin z.2)) B ∧ BlockAdjoints (fun i
    j ↦ d (generator i j)) (fun i : Fin z.2 ↦ finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) B) :
    (∀ r : ℝ, DualWeight (firstTrace X d) r → ∃ B : Positive.Form X.V, Continuous (fun p : X.V ×
      X.V ↦ B p.1 p.2) ∧ (∀ x, Positive.Nonnegative (B x x)) ∧ (∃ x, 0 < (B x x).re) ∧ (∀ k x y,
      B (X.act (includeCompact (cv,z) k) x) (X.act (includeCompact (cv,z) k) y) = B x y) ∧
      BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.1 ↦ finSumFinEquiv (Sum.inl i :
      Fin z.1 ⊕ Fin z.2)) B ∧ BlockAdjoints (fun i j ↦ d (generator i j)) (fun i : Fin z.2 ↦
      finSumFinEquiv (Sum.inr i : Fin z.1 ⊕ Fin z.2)) B ∧ ∀ x y, B x (firstTrace X d y) = (r:ℂ)
      * B x y) ∧ ∃ r, DualWeight (firstTrace X d) r := by
  obtain ⟨ht, hw⟩ := signed_dual_mode (X := X) (d := d) hc hd
  refine ⟨?_, hw⟩
  intro r hr
  obtain ⟨B, hC, hp, hx, hi, hwt⟩ := signed_average_mode (signed_compact_joint (X := X) (d := d) hc) ht r hr
  obtain ⟨hA, hB'⟩ := hB B hC hp hi
  exact ⟨B, hC, hp, hx, hi, hA, hB', hwt⟩

theorem signed_same_sign_adjoints {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) {B
    : Positive.Form X.V} (hC : Continuous (fun u : X.V × X.V ↦ B u.1 u.2)) (hp : ∀ x,
    Positive.Nonnegative (B x x)) (hi : ∀ k x y, B (X.act (includeCompact (cv,z) k) x) (X.act
    (includeCompact (cv,z) k) y) = B x y) :
    (∀ i j : Signature.Axis (cv,z), Covariant.sign i = Covariant.sign j → ∀ x y, B (d (generator
      (finSumFinEquiv i) (finSumFinEquiv j)) x) y = B x (d (generator (finSumFinEquiv j)
      (finSumFinEquiv i)) y)) := by
  intro i j hij x y
  exact adjoint_of_two_skews B _ _ x y
    (signed_real_entry_skew hd hC hp hi i j hij x y)
    (signed_imaginary_entry_skew hd hC hp hi i j hij x y)

theorem signed_weak_operator {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) (U : ℝ →
    X.V →L[ℂ] X.V) (H : Module.End ℂ X.V) (hu : WeakFlow U H) :
    Continuous H := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hc.2.2.1
  have : PolynormableSpace ℂ X.V := hc.1
  have : FirstCountableTopology X.V := hc.2.1
  have : BaireSpace X.V := OpenCell.frechet_baire X.V
  have : SeparatingDual ℂ X.V := SectionTen.Moment.separating
  refine weak_entry_closed_graph H (fun L ↦ ?_)
  exact weak_entry_limit_continuous (fun t : ℝ ↦ (t : ℂ)⁻¹ • ((L.comp (U t)) - L))
    (fun v ↦ L (H v)) (weak_entry_slope hu L)

theorem weak_entry_functional {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℂ V] [BarrelledSpace ℂ V] {U : ℝ → V →L[ℂ] V} {H :
    Module.End ℂ V} (hu : WeakFlow U H) (L : V →L[ℂ] ℂ) :
    Continuous (fun v ↦ L (H v)) := by
  exact weak_entry_limit_continuous (fun t : ℝ ↦ (t : ℂ)⁻¹ • ((L.comp (U t)) - L)) (fun v ↦ L (H v)) (weak_entry_slope hu L)

end BMSZ.Theory.Paper.JAMS
