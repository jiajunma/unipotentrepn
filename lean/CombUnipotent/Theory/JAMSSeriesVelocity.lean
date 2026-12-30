import CombUnipotent.Theory.JAMSSeriesContinuity
import CombUnipotent.Theory.JAMSSeriesCancellation
import CombUnipotent.Theory.JAMSMassDerivative
import CombUnipotent.Theory.JAMSLiftPath
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Theory.JAMSDecayLines

/-! # Weak generators of signed lines and the partial derivatives -/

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

theorem series_conjugate_bound {cv : Bool} {z : Signs} (A : Signature.Sq (cv,z)) (C : Set (Unitary
    cv z)) (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ C, ∀ i j, ‖unitaryColumns cv z (Signature.projection (cv,z) g * A *
      Signature.projection (cv,z) g⁻¹) i j‖ ≤ M := by
  let f : (Fin (z.1+z.2) × Fin (z.1+z.2)) → Unitary cv z → ℂ := fun ij g ↦ unitaryColumns cv z (Signature.projection (cv,z) g * A * Signature.projection (cv,z) g⁻¹) ij.1 ij.2
  have hf : ∀ ij, Continuous (f ij) := by
    intro ij
    let L : Signature.Sq (cv,z) →ₗ[ℝ] ℂ :=
      { toFun := fun a ↦ unitaryColumns cv z a ij.1 ij.2
        map_add' := by intros; simp [unitaryColumns, Matrix.add_apply]
        map_smul' := by intros; simp [unitaryColumns, Matrix.smul_apply] }
    have h := unitary_projection_continuous (cv,z)
    exact L.toContinuousLinearMap.continuous.comp ((h.mul continuous_const).mul (h.comp continuous_inv))
  obtain ⟨M,hM,h⟩ := covariant_coefficient_bound f hf hC
  exact ⟨M,hM,fun g hg i j ↦ h g hg (i,j)⟩

theorem series_line_generator {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d) (c
    : ℝ → Unitary cv z) (hc : OpenCell.Compact.Direction c) :
    ∃ A : Signature.Sq (cv,z), HasDerivAt (Signature.projection (cv,z) ∘ c) A 0 ∧ WeakFlow (fun
      t ↦ operators X (c t)) (signedAction X d A) := by
  obtain ⟨A, ha⟩ := matrix_velocity_ambient (Signature.projection (cv, z)) (unitary_projection_continuous (cv, z)) hc
  exact ⟨A, ha, covariant_signed_flow hd c hc A ha⟩

theorem series_polar_representative {cv : Bool} {z : Signs} (x : Unitary cv z) :
    ∃ (c : ℝ → Unitary cv z) (k : compactPart (cv,z)), OpenCell.Compact.Direction c ∧ x * c (-1
      / 2) = includeCompact (cv,z) k := by
  obtain ⟨c, k, hc, he, _⟩ := compact_representative
    (BMSZ.UnitaryFock.Opposition.metric (cv, z)) (Family.signature_metric_square (cv, z))
    (fun _ ↦ ⟨Family.metric_of_unitary, Family.unitary_of_metric⟩) x
  exact ⟨c, k, hc, he⟩

theorem series_skew_conjugate {cv : Bool} {z : Signs} (c : ℝ → Unitary cv z) (hc :
    OpenCell.Compact.Direction c) (A : Signature.Sq (cv,z)) (ha : HasDerivAt (Signature.projection
    (cv,z) ∘ c) A 0) (g : Unitary cv z) :
    formSkew (cv,z) (Signature.projection (cv,z) g * A * Signature.projection (cv,z) g⁻¹) := by
  exact matrix_velocity_mem (Signature.projection (cv,z)) (unitaryTangent (cv,z)) unitary_projection_difference (conjugate_direction hc g) (covariant_conjugate_velocity c hc A ha g)

theorem series_skew_generator {cv : Bool} {z : Signs} (c : ℝ → Unitary cv z) (hc :
    OpenCell.Compact.Direction c) (A : Signature.Sq (cv,z)) (ha : HasDerivAt (Signature.projection
    (cv,z) ∘ c) A 0) :
    formSkew (cv,z) A := by
  exact matrix_velocity_mem (Signature.projection (cv,z)) (unitaryTangent (cv,z)) unitary_projection_difference hc ha

theorem series_unitary_weak_continuous {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) (c : ℝ →
    Unitary cv z) (hc : OpenCell.Compact.Direction c) (x : X.V) :
    Continuous (fun t ↦ operators X (c t) x) := by
  exact (ht.2.2.2.1 x).comp hc.cont

theorem series_weak_derivative {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [SeparatingDual ℂ V] {U : ℝ → V →L[ℂ] V} {H : Module.End ℂ V} (h : WeakFlow U H) (hu : ∀ x,
    Continuous (fun t ↦ U t x)) (B : ℕ → Positive.Form V) (hp : ∀ n x, Positive.Nonnegative (B n x
    x)) (hc : ∀ n, Continuous fun z : V × V ↦ B n z.1 z.2) (n : ℕ) (v : V) (t : ℝ) :
    HasDerivAt (fun s ↦ (levelSum B n (U s v) (U s v)).re) (levelSlope B n H (U t v)) t := by
  have e := series_weak_diagonal h hu (level_form_continuous B hc n) (level_diagonal_sign B n hp) v t
  rw [series_weak_commutes h v t] at e
  exact mass_derivative_real e

theorem series_weak_initial {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] {U : ℝ →
    V →L[ℂ] V} {H : Module.End ℂ V} (h : WeakFlow U H) (B : ℕ → Positive.Form V) (n : ℕ) (v : V) :
    (levelSum B n (U 0 v) (U 0 v)).re = (levelSum B n v v).re := by
  rw [h.1]

theorem series_unitary_continuous {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (ht : TypeACW unitaryMatrix X d) :
    Continuous (fun p : X.V × Unitary cv z ↦ operators X p.2 p.1) := by
  haveI : SecondCountableTopology (Unitary cv z) :=
    signed_group_second_countable (cv, z)
  letI : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  letI : CompleteSpace X.V := ht.2.2.1
  haveI : PolynormableSpace ℂ X.V := ht.1
  haveI : FirstCountableTopology X.V := ht.2.1
  apply series_joint_of_compact (fun (g : Unitary cv z) (x : X.V) ↦ operators X g x)
  intro C hC
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  exact series_compact_joint (fun g : C ↦ operators X g.val) (series_frechet_orbits ht C)

end BMSZ.Theory.Paper.JAMS
