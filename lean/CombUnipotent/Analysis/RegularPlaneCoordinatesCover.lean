import CombUnipotent.Analysis.RegularPlaneCoordinatesFactor

/-!
# Compact-kernel covers of a group with an axis

The cover need not split over the one-parameter subgroup. The absolute
coordinate is pulled back, and translations are lifted one at a time.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.RegularPlane
open MeasureTheory
open scoped Pointwise

variable {E G : Type*}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BaireSpace G]
  [SigmaCompactSpace E]

/-- Compact-kernel surjections onto a Hausdorff Baire group are proper
for sigma-compact source. This also handles noncentral finite kernels. -/
theorem compact_preimage (p : E →* G) (hs : Function.Surjective p) (hc : Continuous p)
    (hk : IsCompact (p.ker : Set E)) (S : Set G) (hS : IsCompact S) :
    IsCompact (p ⁻¹' S) := by
  let K := compactCovering E
  have hK (n) : IsCompact (K n) := isCompact_compactCovering E n
  have hu : ⋃ n, p '' (K n) = Set.univ := by
    rw [← Set.image_iUnion,show ⋃ n, K n = Set.univ from iUnion_compactCovering E,
      Set.image_univ,Set.range_eq_univ.mpr hs]
  obtain ⟨n,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i ↦ ((hK i).image hc).isClosed) hu
  let V := fun g : E ↦ (fun z ↦ (p g)⁻¹*z) ⁻¹' interior (p '' K n)
  have hv (g) : IsOpen (V g) := isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hcov : S ⊆ ⋃ g, V g := by
    intro z _
    obtain ⟨g,hg⟩ := hs (z*y⁻¹)
    exact Set.mem_iUnion.mpr ⟨g,by
      change (p g)⁻¹*z ∈ interior (p '' K n)
      rwa [hg,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]⟩
  obtain ⟨s,hs'⟩ := hS.elim_finite_subcover V hv hcov
  apply IsCompact.of_isClosed_subset
    ((s.finite_toSet.isCompact.mul (hK n)).mul hk) (hS.isClosed.preimage hc)
  intro x hx
  obtain ⟨g,hg,hgx⟩ := Set.mem_iUnion₂.mp (hs' hx)
  obtain ⟨k,hk,hpk⟩ := interior_subset (show (p g)⁻¹ * p x ∈ interior (p '' K n) from hgx)
  refine Set.mem_mul.mpr ⟨g*k,Set.mem_mul.mpr ⟨g,hg,k,hk,rfl⟩,(g*k)⁻¹*x,?_,mul_inv_cancel_left _ _⟩
  change p ((g*k)⁻¹*x) = 1
  rw [map_mul,map_inv,map_mul,hpk,mul_inv_cancel_left,inv_mul_cancel]

def Axis.pull (A : Axis G) (p : E →* G) (hs : Function.Surjective p)
    (hc : Continuous p) (hk : IsCompact (p.ker : Set E)) : Axis E where
  t x := A.t (p x)
  cont := A.cont.comp hc
  proper S hS := compact_preimage p hs hc hk _ (A.proper S hS)
  shift r := by
    obtain ⟨y,hy⟩ := A.shift r
    obtain ⟨g,hg⟩ := hs y
    exact ⟨g,fun x ↦ by rw [map_mul,hg,hy]⟩
  dist g x := by rw [map_mul,map_inv,A.dist]

variable [T2Space E] [MeasurableSpace E] [BorelSpace E] (de : Measure E) [de.IsHaarMeasure]
  {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {τ : Action E Q}

/-- No factorization of the unitary action through the base is assumed. -/
theorem weak_cover (A : Axis G) (p : E →* G) (hs : Function.Surjective p)
    (hc : Continuous p) [Finite p.ker]
    (hτ : ∀ v, Continuous (fun x ↦ τ x v)) : WeakRegular de τ :=
  (A.pull p hs hc (Set.toFinite (p.ker : Set E)).isCompact).weak de hτ

end BMSZ.Analysis.Positive.RegularPlane
