import CombUnipotent.Theory.JAMSSignedBlockEntries
import CombUnipotent.Theory.JAMSUnitarySpans
import CombUnipotent.Theory.JAMSDifferentialExt
import CombUnipotent.Analysis.QuotientDualGraph
import CombUnipotent.Analysis.OpenCellGeometryOpen

/-! # Continuity of weak velocities and the signed compact action -/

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

theorem matrix_continuous_of_span {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G → Mat n}
    {X : Action G} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hs : Family.spansLie
    Family.linear m) (h : ∀ A ∈ Family.directions m, Continuous (matrixAction X d A)) (A : Mat n) :
    Continuous (matrixAction X d A) := by
  have htop := (Family.linear_spans_iff m).mp hs
  have ha : A ∈ Submodule.span ℂ (Family.directions m) := by
    rw [htop]
    exact Submodule.mem_top
  refine Submodule.span_induction (motive := fun x _ ↦ Continuous (matrixAction X d x)) ?_ ?_ ?_ ?_ ha
  · intro a hA
    exact h a hA
  · rw [map_zero]
    exact continuous_const
  · intro x y hx hy ihx ihy
    rw [map_add]
    exact ihx.add ihy
  · intro c x hx ih
    rw [map_smul]
    exact continuous_const.smul ih

theorem matrix_continuous_on_direction {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} {m : G →
    Mat n} {X : Action G} {d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates m X
    d) (hw : ∀ (U : ℝ → X.V →L[ℂ] X.V) (H : Module.End ℂ X.V), WeakFlow U H → Continuous H) (A :
    Mat n) (ha : A ∈ Family.directions m) :
    Continuous (matrixAction X d A) := by
  obtain ⟨c, hc, hv⟩ := ha
  exact hw _ _ (matrix_flow hd c hc A hv)

theorem signed_compact_joint {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : TypeACW unitaryMatrix X d) :
    Continuous (fun p : X.V × ↥(compactPart (cv,z)) ↦ X.act (includeCompact (cv,z) p.2) p.1) := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hc.2.2.1
  have : PolynormableSpace ℂ X.V := hc.1
  have : FirstCountableTopology X.V := hc.2.1
  haveI : CompactSpace ↥(compactPart (cv, z)) := compact_part_compact (cv, z)
  exact OpenCell.Compact.jointly
    (σ := (operators X).comp (includeCompact (cv, z)))
    (fun v ↦ (hc.2.2.2.1 v).comp (include_continuous (cv, z)))

theorem signed_entries_continuous {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hc : ∀ A : Mat (z.1+z.2), Continuous
    (matrixAction X d A)) :
    ∀ i j, Continuous (d (generator i j)) := by
  intro i j
  exact hc (Matrix.single i j 1)

theorem weak_entry_closed_graph {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℂ V] [BaireSpace V] [CompleteSpace V]
    [FirstCountableTopology V] [SeparatingDual ℂ V] (H : Module.End ℂ V) (hw : ∀ L : V →L[ℂ] ℂ,
    Continuous (fun x ↦ L (H x))) :
    Continuous H := by
  apply QuotientDual.continuous_of_graph H
  intro x y z hx hy
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact tendsto_nhds_unique (((hw L).tendsto x).comp hx) ((L.continuous.tendsto y).comp hy)

theorem weak_entry_limit_continuous {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℂ V] [BarrelledSpace ℂ V] (A : ℝ → V →L[ℂ] ℂ) (F : V → ℂ)
    (h : ∀ x, Tendsto (fun t ↦ A t x) (𝓝[≠] (0:ℝ)) (𝓝 (F x))) :
    Continuous F := by
  exact (continuousLinearMapOfTendsto A (tendsto_pi_nhds.mpr h : Tendsto (fun t x ↦ A t x) (𝓝[≠] (0 : ℝ)) (𝓝 F))).continuous

theorem weak_entry_slope {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℂ V] {U : ℝ → V →L[ℂ] V} {H : Module.End ℂ V} (hu :
    WeakFlow U H) (L : V →L[ℂ] ℂ) (v : V) :
    Tendsto (fun t : ℝ ↦ (fun t : ℝ ↦ (t : ℂ)⁻¹ • ((L.comp (U t)) - L)) t v) (𝓝[≠] 0) (𝓝 (L (H
      v))) := by
  change Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (L (U t v) - L v)) (𝓝[≠] 0) (𝓝 (L (H v)))
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hu.2.2 v L)
  simpa only [zero_add, hu.1, Complex.real_smul, Complex.ofReal_inv] using h

end BMSZ.Theory.Paper.JAMS
