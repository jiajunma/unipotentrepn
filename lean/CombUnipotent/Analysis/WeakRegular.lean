import CombUnipotent.Analysis.RegularPacket
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Matrix approximation by regular coefficients -/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {dg : Measure G} [dg.IsHaarMeasure]
  {K : Subgroup G} [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {dk : Measure K} [IsProbabilityMeasure dk] {Ξ : G → ℝ}
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action G Q}
  {r : ℕ}

/-- Weak containment in the regular representation, in the simultaneous
compact approximation formulation. A common multiplicity space is required
for the entire matrix, even for its off-diagonal entries. -/
def WeakRegular (dg : Measure G) (τ : Action G Q) : Prop :=
  ∀ (r : ℕ) (v : Fin r → Q) (C : Set G), IsCompact C →
    ∀ ε : ℝ, 0 < ε → ∃ R : Packet G r, ∀ i j g, g ∈ C →
      ‖R.entry dg i j g - coeff τ (v i) (v j) g‖ ≤ ε

omit [T2Space G] [IsTopologicalGroup G] [BorelSpace G] [dg.IsHaarMeasure] in
/-- Fix the uniform control at the identity simultaneously with
eventual uniform approximation on any prescribed compact set. -/
theorem WeakRegular.packets (hw : WeakRegular dg τ) (v : Fin r → Q) :
    ∃ R : ℕ → Packet G r,
      (∀ n i, ‖(R n).entry dg i i 1‖ ≤ ‖coeff τ (v i) (v i) 1‖ + 1) ∧
      (∀ C : Set G, IsCompact C → ∀ᶠ n in atTop, ∀ i j g, g ∈ C →
        ‖(R n).entry dg i j g - coeff τ (v i) (v j) g‖ ≤ 1 / ((n : ℝ) + 1)) := by
  let L := CompactExhaustion.choice G
  choose R hR using fun n : ℕ ↦
    hw r v (insert 1 (L n)) ((L.isCompact n).insert 1) (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨R, fun n i ↦ ?_, fun C hC ↦ ?_⟩
  · have h := hR n i i 1 (Set.mem_insert _ _)
    have h' : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    exact (norm_le_norm_sub_add _ (coeff τ (v i) (v i) 1)).trans (by linarith)
  · obtain ⟨m, hm⟩ := L.exists_superset_of_isCompact hC
    filter_upwards [eventually_ge_atTop m] with n hn i j g hg
    exact hR n i j g (Set.mem_insert_of_mem _ (L.subset hn (hm hg)))

end BMSZ.Analysis.Positive
