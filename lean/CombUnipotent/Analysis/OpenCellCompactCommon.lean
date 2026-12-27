import CombUnipotent.Analysis.OpenCellCompactHilbert

/-! # Common L² closure for compact sections and their duals -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Induction
open scoped InnerProductSpace

variable {G H Y Y' E F W U V D K Q : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [PolynormableSpace ℂ U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup D] [Module ℂ D] [UniformSpace D] [IsUniformAddGroup D]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {σ : G → U →L[ℂ] U}
  {M : Induction.Model H Y F W χ ρ} {N : Induction.Model H Y' V D χ σ}
  [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {P : Picture M K} {R : Picture N K}
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  {ν : Measure K} [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  {B : Pairing E U} {j : E →L[ℂ] Q} {v : U →L⋆[ℂ] Q}
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] {z : K → Z}

omit [CompactSpace K] [BorelSpace K] [SecondCountableTopology K] [IsFiniteMeasure ν]
  [ν.IsOpenPosMeasure] in
private theorem transfer (L : C(K,Q) →L[ℂ] Lp Q 2 ν) {f : C(K,Q)} {I : Type*} {g : I → C(K,Q)}
      (h : f ∈ closure (Set.range g)) : L f ∈ closure (Set.range (L ∘ g)) := by
    apply closure_minimal (t := (L ⁻¹' closure (Set.range (L ∘ g)))) _
      (isClosed_closure.preimage L.continuous) h
    rintro _ ⟨x,rfl⟩
    exact subset_closure (Set.mem_range_self x)
omit [ν.IsOpenPosMeasure] in
theorem common (hz : Continuous z)
    (hj : DenseRange j) (hv : DenseRange v)
    (hP : ∀ k, DenseRange (P.ev k)) (hR : ∀ k, DenseRange (R.ev k))
    (a : FlagSection P z) (b : FlagSection R z)
    (he : ∀ d c x y, z x = z y →
      dist (v (R.ev x d)) (j (P.ev x c)) = dist (v (R.ev y d)) (j (P.ev y c))) :
    closure (Set.range (image ν P j)) = closure (Set.range (image ν R v)) := by
  let L := ContinuousMap.toLp (E := Q) 2 ν ℂ
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨x,rfl⟩
    exact transfer L (g := sections R v) (b.closure hz hv hR Complex.conj_ofReal
      (sections P j x) (fun y k l h ↦ (dist_comm _ _).trans
        ((he y x k l h).trans (dist_comm _ _))))
  · apply closure_minimal _ isClosed_closure
    rintro _ ⟨y,rfl⟩
    exact transfer L (g := sections P j) (a.closure hz hj hP (fun _ ↦ rfl)
      (sections R v y) (he y))

def hilbert (ν : Measure K) [IsFiniteMeasure ν] (P : Picture M K) (j : E →L[ℂ] Q) :
    Submodule ℂ (Lp Q 2 ν) :=
  (LinearMap.range (image ν P j).toLinearMap).topologicalClosure

def primal (ν : Measure K) [IsFiniteMeasure ν] (P : Picture M K) (j : E →L[ℂ] Q) :
    fixed M.δ →L[ℂ] hilbert ν P j :=
  (image ν P j).codRestrict _ (fun x ↦ subset_closure (Set.mem_range_self x))

def contra (h : closure (Set.range (image ν P j)) = closure (Set.range (image ν R v))) :
    fixed N.δ →L⋆[ℂ] hilbert ν P j :=
  (image ν R v).codRestrict _ (fun y ↦ by
    change image ν R v y ∈ closure (Set.range (image ν P j))
    rw [h]
    exact subset_closure (Set.mem_range_self y))

omit [ν.IsOpenPosMeasure] in
theorem primal_dense : DenseRange (primal ν P j) := by
  intro w
  rw [closure_subtype,← Set.range_comp]
  exact w.property

omit [ν.IsOpenPosMeasure] in
theorem contra_dense (h : closure (Set.range (image ν P j)) = closure (Set.range (image ν R v))) :
    DenseRange (contra h) := by
  intro w
  rw [closure_subtype,← Set.range_comp]
  change w.val ∈ closure (Set.range (image ν R v))
  rw [← h]
  exact w.property

end Compact
end BMSZ.Analysis.OpenCell
