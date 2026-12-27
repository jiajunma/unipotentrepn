import CombUnipotent.Analysis.SphericalRootsCriterion

/-! # The orbit embedding follows from the root coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity MeasureTheory Filter Topology
open scoped Pointwise

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {B K M L : Subgroup G} [LocallyCompactSpace B] [CompactSpace K] [CompactSpace M]
  {C : Triangular.Chart B (w o)} {D : ANCoordinates B K} {O : Opposite C K M L}

namespace Expression
variable (E : Expression D O) (A : Model C K z)

include E A in
theorem intersection (l : L) (hl : (l : G) ∈ B) : l = 1 := by
  let b : B := ⟨l,hl⟩
  have hm := E.in_compact A l (A.positive_block b)
  let k : K := ⟨l,O.compact hm⟩
  have hk : D.β (k : G) = 1 := by simpa using D.read_β 1 k
  have hb : D.β (b : G) = b := by simpa using D.read_β b 1
  exact Subtype.ext (congrArg (Subtype.val : B → G) (hb.symm.trans hk))

include E A in
theorem injective : Function.Injective (Orbit.coordinate B L.subtype) := by
  rintro ⟨l,b⟩ ⟨r,c⟩ he
  change (b : G) * (l : G)⁻¹ = (c : G) * (r : G)⁻¹ at he
  have h : (((l⁻¹ * r : L)) : G) = (b : G)⁻¹ * c := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,eq_inv_mul_iff_mul_eq,
      ← mul_assoc,he,inv_mul_cancel_right]
  have hi := E.intersection A (l⁻¹*r)
    (show (((l⁻¹ * r : L)) : G) ∈ B by rw [h]; exact B.mul_mem (B.inv_mem b.property) c.property)
  have hl := inv_mul_eq_one.mp hi
  subst r
  exact Prod.ext rfl (Subtype.ext (mul_right_cancel he))

include E A in
theorem compact_inverse {U : Set G} (hu : IsCompact U) (hm : U ⊆ cell B L) :
    IsCompact ((Orbit.coordinate B L.subtype) ⁻¹' U) := by
  rcases U.eq_empty_or_nonempty with h|h
  · simp [h]
  have hχ : Continuous D.weight := by
    rw [show D.weight = _ from funext (weight C D)]
    exact ((half R).continuous.comp (C.H_cont.comp D.cont_β)).rexp
  have hs : Continuous (score A D) :=
    (principal_cont.comp (A.cont.comp continuous_id'.inv)).matrix_det.abs.mul (hχ.pow 2)
  obtain ⟨x,hx,hmin⟩ := hu.exists_isMinOn h hs.continuousOn
  have hp : 0 < score A D x := mul_pos (abs_pos.mpr (O.test_nonzero A (hm hx)))
    (pow_pos (D.weight_pos _) _)
  let V := {l : L | score A D x ≤ density D l}
  have hv : IsCompact V := E.compact hp
  let W := U * (Subtype.val '' V)
  have hw : IsCompact W := hu.mul (hv.image continuous_subtypeVal)
  have hb : IsCompact ((Subtype.val : B → G) ⁻¹' W) :=
    (closed_B D).isClosedEmbedding_subtypeVal.isCompact_preimage hw
  have hc : Continuous (Orbit.coordinate B L.subtype) :=
    (continuous_subtypeVal.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst).inv
  refine IsCompact.of_isClosed_subset (hv.prod hb) (hu.isClosed.preimage hc) ?_
  rintro ⟨l,b⟩ hx'
  change (b : G) * (l : G)⁻¹ ∈ U at hx'
  have hl : l ∈ V := by
    change score A D x ≤ density D l
    rw [← O.score_eq A D b]
    exact hmin hx'
  exact ⟨hl,Set.mem_mul.mpr ⟨_,hx',_,⟨l,hl,rfl⟩,inv_mul_cancel_right _ _⟩⟩

include E A in
theorem embedding : IsEmbedding (Orbit.coordinate B L.subtype) := by
  let f := Orbit.coordinate B L.subtype
  have hf : Continuous f :=
    (continuous_subtypeVal.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst).inv
  have hp : IsProperMap (Set.rangeFactorization f) := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf.rangeFactorization,?_⟩
    intro U hu
    have he : Set.rangeFactorization f ⁻¹' U = f ⁻¹' (Subtype.val '' U) := by
      ext p
      change Set.rangeFactorization f p ∈ U ↔ f p ∈ Subtype.val '' U
      exact ⟨fun h ↦ ⟨_,h,rfl⟩,fun ⟨y,h,he⟩ ↦ (Subtype.ext he : y = Set.rangeFactorization f p) ▸ h⟩
    rw [he]
    exact E.compact_inverse A (hu.image continuous_subtypeVal) (by rintro _ ⟨y,_,rfl⟩; exact y.prop)
  have he := IsClosedEmbedding.of_continuous_injective_isClosedMap hf.rangeFactorization
    (Set.rangeFactorization_injective.mpr (E.injective A)) hp.isClosedMap
  exact IsEmbedding.subtypeVal.comp he.isEmbedding

include E A in
theorem open_embedding (hd : Dense (cell B L)) :
    IsOpenEmbedding (Orbit.coordinate B L.subtype) := by
  refine ⟨E.embedding A,?_⟩
  have he : cell B L = {x | A.test x ≠ 0} := Set.ext fun x ↦
    ⟨O.test_nonzero A,E.boundary A (hd x)⟩
  change IsOpen (cell B L)
  rw [he]
  exact isOpen_ne_fun (principal_cont.comp (A.cont.comp continuous_id'.inv)).matrix_det continuous_const

end Expression
end BMSZ.Analysis.Positive.ClassicalRoots
