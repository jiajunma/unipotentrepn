import CombUnipotent.Analysis.SphericalRootsOrbit
import CombUnipotent.Analysis.SphericalRootsPositive

/-! # An algebraic criterion for coverage of the open orbit -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Coordinates
open RootDensity MeasureTheory Filter Topology

variable {R : Signature} {n z : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K]
  (P : Coordinates R B K M L n z)

/-- The compact stabilizer of the positive-root subspace is contained in M. -/
def Stabilizer := ∀ k : K, Preserves (P.matrix.rep k) → (k : G) ∈ M

/-- The compact centralizer meets every component. -/
def Components (M : Subgroup G) := ∀ g : G, ∃ m : M, (m : G) ∈ connectedComponent g

omit [CompactSpace K] in
theorem stabilizer_iff (h : P.Stabilizer) (k : K) :
    Preserves (P.matrix.rep k) ↔ (k : G) ∈ M :=
  ⟨h k,fun hk ↦ P.opposite.central_preserves P.matrix ⟨k,hk⟩⟩

theorem nonzero_mem (h : P.Stabilizer) {x : G} (hx : P.matrix.test x ≠ 0) :
    x ∈ cell B L := by
  let f (i : ℕ) := Model.compactPart (C := P.chart) P.D x i
  have : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨k,_,φ,hφ,hk⟩ := isCompact_univ.tendsto_subseq (x := f) fun i ↦ Set.mem_univ _
  have hs : Tendsto (fun i ↦ (φ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hm : (k : G) ∈ M := h k (P.matrix.limit_preserves P.D hx hs hk)
  have hd : (k : G)⁻¹ ∈ cell B L := P.opposite.compact_mem ⟨k,hm⟩
  have hu : Tendsto (fun i ↦ ((f (φ i) : K) : G)⁻¹) atTop (𝓝 (k : G)⁻¹) :=
    ((continuous_subtypeVal.tendsto k).comp hk).inv
  obtain ⟨i,hi⟩ := (hu.eventually (P.embedding.isOpen_range.mem_nhds hd)).exists
  let r : ℝ := φ i
  let y := x * (ray P.chart r)⁻¹
  have hy : (P.D.κ y : G) ∈ cell B L := by
    change ((P.D.κ y)⁻¹ : K).val⁻¹ ∈ cell B L at hi
    rwa [Subgroup.coe_inv,inv_inv] at hi
  have hw := P.opposite.move hy (P.D.β y) r
  rw [P.D.reconstruct] at hw
  exact (inv_mul_cancel_right x _ : x * (ray P.chart r)⁻¹ * ray P.chart r = x) ▸ hw

theorem cell_test (h : P.Stabilizer) (x : G) : x ∈ cell B L ↔ P.matrix.test x ≠ 0 :=
  ⟨P.opposite.test_nonzero P.matrix,P.nonzero_mem h⟩

theorem full (h : P.Stabilizer) (hc : Components M) (dg : Measure G) [dg.IsHaarMeasure] :
    FullMeasure B L dg := by
  have := P.locallyCompact
  have hh (g : G) : ∃ k : K, (k : G) ∈ connectedComponent g ∧
      Preserves (P.matrix.rep k) := by
    obtain ⟨m,hm⟩ := hc g
    exact ⟨⟨m,P.opposite.compact m.property⟩,hm,P.opposite.central_preserves P.matrix m⟩
  exact (P.matrix.generic dg hh).mono fun _ hx ↦ P.nonzero_mem h hx

theorem full_connected [ConnectedSpace G] (h : P.Stabilizer)
    (dg : Measure G) [dg.IsHaarMeasure] : FullMeasure B L dg :=
  P.full h (fun g ↦ ⟨1,by simp⟩) dg

end BMSZ.Analysis.Positive.ClassicalRoots.Coordinates
