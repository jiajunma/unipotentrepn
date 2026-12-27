import CombUnipotent.Analysis.SphericalRootsStabilizer

/-! # Necessary and sufficient conditions for the open orbit to be conull -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory Filter Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {B K M L : Subgroup G} {C : Triangular.Chart B (w o)}

/-- Meeting each nonempty open and closed set is sufficient even without
local connectedness. -/
def Meets (M : Subgroup G) := ∀ U : Set G, IsClopen U → U.Nonempty → ∃ m : M, (m : G) ∈ U

omit [T2Space G] in
theorem Opposite.meets_of_dense (O : Opposite C K M L) (hd : Dense (cell B L)) : Meets M := by
  intro U hu hne
  obtain ⟨x,hx,hx'⟩ := hd.exists_mem_open hu.isOpen hne
  obtain ⟨b,l,rfl⟩ := (cell_iff _ _ _).mp hx
  obtain ⟨⟨m,y⟩,rfl⟩ := O.split.surjective l
  let f (p : (Coord R.rank × Coord n) × Coord n) :=
    (C.split p.1 : G) * (O.split (m,p.2) : G)⁻¹
  have hf : Continuous f := (continuous_subtypeVal.comp (C.split.continuous.comp continuous_fst)).mul
    (continuous_subtypeVal.comp (O.split.continuous.comp
      (continuous_const.prodMk continuous_snd))).inv
  have hh : IsClopen (f ⁻¹' U) := hu.preimage hf
  have ha : (C.split.symm b,y) ∈ f ⁻¹' U := by
    simpa only [Set.mem_preimage,f,C.split.apply_symm_apply] using hx'
  have hb : ((0,0),0) ∈ f ⁻¹' U := isPreconnected_univ.subset_isClopen hh
    ⟨_,Set.mem_univ _,ha⟩ (Set.mem_univ _)
  exact ⟨m⁻¹,by simpa only [Set.mem_preimage,f,C.one,Subgroup.coe_one,one_mul,
    O.read,show opposite C O.longest 0 = 1 from O.zero,inv_one,mul_one,Subgroup.coe_inv] using hb⟩

namespace Coordinates
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [LocallyCompactSpace B] [CompactSpace K] [CompactSpace M]
  (P : Coordinates R B K M L n z) (dg : Measure G) [dg.IsHaarMeasure]

omit [CompactSpace M] in
theorem full_of_meets (hs : P.Stabilizer) (hm : Meets M) : FullMeasure B L dg := by
  have := P.locallyCompact
  have hc : Continuous P.matrix.test :=
    (principal_cont.comp (P.matrix.cont.comp continuous_id'.inv)).matrix_det
  have h : ∀ᵐ x ∂dg, P.matrix.test x ≠ 0 := by
    apply coefficient_null_clopen dg hc P.matrix.exterior P.matrix.evaluation P.matrix.coefficient
    intro U hu he
    obtain ⟨m,h⟩ := hm U hu he
    refine ⟨m,h,P.opposite.test_nonzero P.matrix ?_⟩
    simpa only [Subgroup.coe_inv,inv_inv] using P.opposite.compact_mem m⁻¹
  exact h.mono fun _ hx ↦ P.nonzero_mem hs hx

theorem full_iff : FullMeasure B L dg ↔ P.Stabilizer ∧ Meets M := by
  refine ⟨fun h ↦ ?_,fun h ↦ P.full_of_meets dg h.1 h.2⟩
  have hd := (P.full_iff_dense dg).mp h
  exact ⟨P.stabilizer_of_dense hd,P.opposite.meets_of_dense hd⟩

theorem full_components_iff [LocallyConnectedSpace G] :
    FullMeasure B L dg ↔ P.Stabilizer ∧ Components M := by
  refine ⟨fun h ↦ ?_,fun h ↦ P.full h.1 h.2 dg⟩
  obtain ⟨hs,hm⟩ := (P.full_iff dg).mp h
  exact ⟨hs,fun x ↦ hm (connectedComponent x)
    ⟨isClosed_connectedComponent,isOpen_connectedComponent⟩ ⟨x,mem_connectedComponent⟩⟩

theorem full_connected_iff [ConnectedSpace G] : FullMeasure B L dg ↔ P.Stabilizer :=
  ⟨fun h ↦ ((P.full_iff dg).mp h).1,fun h ↦ P.full_connected h dg⟩

include dg in
theorem axis_estimate (hs : P.Stabilizer) (hm : Meets M) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ R.chamber,
      Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) ≤
        P.D.sphericalFunction (probability K) (P.a t) ∧
      P.D.sphericalFunction (probability K) (P.a t) ≤ c * poly P.expression.factors.length t *
        Real.exp (-rho R.kind.alpha R.kind.beta (R.kind.nu R.dim) t) := by
  have := P.locallyCompact
  have := P.right dg
  exact P.estimate (P.full_of_meets dg hs hm) (probability K)

end Coordinates
end BMSZ.Analysis.Positive.ClassicalRoots
