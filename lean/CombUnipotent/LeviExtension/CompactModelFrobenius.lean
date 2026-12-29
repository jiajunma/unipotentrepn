import CombUnipotent.LeviExtension.CompactModelEvaluation
import CombUnipotent.LeviExtension.CompactModelRealization

/-! # Frobenius reciprocity with the full Levi coefficient module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open FineExterior Analysis.OpenCell.Compact
open Analysis.StarExact.Decay

variable {T : Action K} [FiniteDimensional ℂ T.V]
variable (hc : ∀ v, Continuous fun k ↦ T.act k v)

include hc in
theorem compactWeights_regular (p : compactWeights S T) (v : T.V) :
    (fun k ↦ p.val (T.act k v)) ∈ compactCoefficients K X.V := by
  let u : T.V →ₗ[ℂ] (K → X.V) := LinearMap.pi fun k ↦ p.val.toLinearMap.comp (T.act k)
  refine ⟨p.val.continuous.comp (hc v),LinearMap.range u,inferInstance,fun k ↦
    ⟨T.act k v,?_⟩⟩
  funext l
  change p.val (T.act l (T.act k v)) = p.val (T.act (l*k) v)
  rw [map_mul]
  rfl

def compactCoefficientMap (hc : ∀ v, Continuous fun k ↦ T.act k v)
    (p : compactWeights S T) : T.V →ₗ[ℂ] compactModule S :=
  (LinearMap.pi fun k ↦ p.val.toLinearMap.comp (T.act k)).codRestrict _
    fun v ↦ ⟨compactWeights_regular hc p v, compactWeights_coefficient p v⟩

variable [IsTopologicalGroup G] [CompactSpace K] {A : Set (ℝ → K)}
  (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
  (m : LeviLaw S) (h : TrivialOverlap D)

include s ha m hc in
theorem compactAtOne_surjective : Function.Surjective (compactAtOne S h T) := by
  intro p
  let e := compactSectionImage s ha m h
  let f : T.V →ₗ[ℂ] Y.V := (finiteSpace K.subtype (operators Y)).subtype.comp
    (e.symm.toLinearMap.comp (compactCoefficientMap hc p))
  have hv (v : T.V) (k : K) : S.realize (f v) k = p.val (T.act k v) := by
    exact congrArg (fun t : compactModule S ↦ t.val k)
      (e.apply_symm_apply (compactCoefficientMap hc p v))
  have hf : f.toContinuousLinearMap ∈ Hom K.subtype T Y := by
    intro k v
    apply compactRestriction_injective S
    funext l
    change S.realize (f (T.act k v)) l = S.realize (Y.act k (f v)) l
    rw [S.translate,hv]
    change _ = S.realize (f v) (↑(l*k) : G)
    rw [hv,map_mul]
    rfl
  refine ⟨⟨_,hf⟩,?_⟩
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change S.realize (f v) ((1 : K) : G) = p.val v
  rw [hv,map_one]
  rfl

/-- Evaluation at one. Its inverse sends p and v to the section
whose restriction is k ↦ p(T(k)v) in the right translation convention. -/
def compactReciprocity (s : CompactSections S A) (ha : ∀ d ∈ A, Direction d)
    (m : LeviLaw S) (h : TrivialOverlap D)
    (hc : ∀ v, Continuous fun k ↦ T.act k v) :
    Hom K.subtype T Y ≃ₗ[ℂ] compactWeights S T :=
  LinearEquiv.ofBijective _ ⟨compactAtOne_injective S h T,
    compactAtOne_surjective hc s ha m h⟩

theorem compactReciprocity_inverse (p : compactWeights S T) (v : T.V) (k : K) :
    S.realize (((compactReciprocity s ha m h hc).symm p).val v) k =
      p.val (T.act k v) := by
  rw [← compactAtOne_apply S h T]
  exact congrArg (fun q : compactWeights S T ↦ q.val (T.act k v))
    ((compactReciprocity s ha m h hc).apply_symm_apply p)

end BMSZ.Theory.LeviExtension
