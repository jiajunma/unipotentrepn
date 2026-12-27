import CombUnipotent.Analysis.SphericalRootsCompact

/-! # Constructing the Iwasawa homeomorphism from a dense product -/

noncomputable section
namespace BMSZ.Analysis.Positive.Triangular.Chart
open MeasureTheory Topology
open scoped Pointwise

variable {r n : ℕ} {w : Coord r → Coord n} {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {B K : Subgroup G} [CompactSpace K] (C : Chart B w)

omit [IsTopologicalGroup G] [T2Space G] in
include C in
theorem local_B : LocallyCompactSpace B := C.split.symm.isClosedEmbedding.locallyCompactSpace

include C in
theorem closed : IsClosed (B : Set G) := by
  have := C.local_B
  exact closed_of_lc B

include C in
theorem intersection (b : B) (hb : (b : G) ∈ K) : b = 1 := by
  have hs : IsCompact ((Subtype.val : B → G) ⁻¹' (K : Set G)) :=
    C.closed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_iff_compactSpace.mpr inferInstance)
  exact C.compact_trivial hs K.one_mem (fun _ hx _ hy ↦ K.mul_mem hx hy) b hb

def product (B K : Subgroup G) (p : K × B) := p.2.val * p.1.val⁻¹

omit [T2Space G] [CompactSpace K] in
theorem product_cont : Continuous (product B K) :=
  (continuous_subtypeVal.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst).inv

include C in
theorem injective : Function.Injective (product B K) := by
  rintro ⟨k,b⟩ ⟨l,c⟩ h
  change (b : G) * (k : G)⁻¹ = (c : G) * (l : G)⁻¹ at h
  have he : (↑(b⁻¹ * c : B) : G) = (k : G)⁻¹ * (l : G) := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,eq_comm,eq_inv_mul_iff_mul_eq,
      ← mul_assoc,h,inv_mul_cancel_right]
  have hb := C.intersection (K := K) (b⁻¹*c)
    (he.symm ▸ K.mul_mem (K.inv_mem k.property) l.property)
  have hc := inv_mul_eq_one.mp hb
  subst c
  exact Prod.ext (Subtype.ext (inv_injective (mul_left_cancel h))) rfl

include C in
theorem product_proper [SecondCountableTopology G] : IsProperMap (product B K) := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨product_cont,fun U hu ↦ ?_⟩
  have hk : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hb : IsCompact ((Subtype.val : B → G) ⁻¹' (U * (K : Set G))) :=
    C.closed.isClosedEmbedding_subtypeVal.isCompact_preimage (hu.mul hk)
  refine IsCompact.of_isClosed_subset (isCompact_univ.prod hb)
    (hu.isClosed.preimage product_cont) ?_
  rintro ⟨k,b⟩ h
  exact ⟨Set.mem_univ _,Set.mem_mul.mpr ⟨_,h,k,k.property,inv_mul_cancel_right _ _⟩⟩

include C in
theorem surjective (hd : Dense ((B : Set G) * (K : Set G))) :
    Function.Surjective (product B K) := by
  have hh := C.closed.mul_right_of_isCompact
    (show IsCompact (K : Set G) from isCompact_iff_compactSpace.mpr inferInstance)
  intro x
  obtain ⟨b,hb,k,hk,rfl⟩ := Set.mem_mul.mp (hh.closure_subset (hd x))
  exact ⟨((⟨k,hk⟩ : K)⁻¹,⟨b,hb⟩),by simp [product]⟩

def iwasawa [SecondCountableTopology G] (hd : Dense ((B : Set G) * (K : Set G))) :
    ANCoordinates B K where
  split := (Equiv.ofBijective _ ⟨C.injective,C.surjective hd⟩).toHomeomorphOfContinuousClosed
    product_cont C.product_proper.isClosedMap
  mul _ _ := rfl

end BMSZ.Analysis.Positive.Triangular.Chart
