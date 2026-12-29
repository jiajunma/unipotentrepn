import CombUnipotent.LeviExtension.CompactModelFunctions

/-! # Right finite coefficients on the actual compact restriction -/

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

/-- Restrict the given realization without changing its coefficient space. -/
def compactRestriction (S : Sections D X Y) : Y.V →ₗ[ℂ] (K → X.V) :=
  LinearMap.pi fun k ↦ (value S k).toLinearMap

theorem compactRestriction_injective (S : Sections D X Y) :
    Function.Injective (compactRestriction S) := by
  intro x y h
  apply sub_eq_zero.mp
  apply S.separates
  intro k
  rw [map_sub,sub_apply,sub_eq_zero]
  exact congrFun h k

theorem compactRestriction_translate (S : Sections D X Y) (y : Y.V) (k : K) :
    compactRestriction S (Y.act k y) = fun x ↦ compactRestriction S y (x*k) :=
  funext fun x ↦ S.translate k x y

theorem compactRestriction_iff (S : Sections D X Y) (y : Y.V) :
    compactRestriction S y ∈ compactCoefficients K X.V ↔
      y ∈ finiteSpace K.subtype (operators Y) := by
  let U := Submodule.span ℂ (Set.range fun k : K ↦ Y.act k y)
  change _ ↔ Module.Finite ℂ U
  constructor
  · rintro ⟨_,W,fw,hw⟩
    have h : U ≤ W.comap (compactRestriction S) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact Submodule.mem_comap.mpr
        (by rw [compactRestriction_translate]; exact hw k)
    let v : U →ₗ[ℂ] W := (compactRestriction S).restrict h
    apply FiniteDimensional.of_injective v
    exact fun _ _ e ↦ Subtype.ext (compactRestriction_injective S (congrArg Subtype.val e))
  · intro f
    refine ⟨(S.realize y).continuous.comp continuous_subtypeVal,
      U.map (compactRestriction S),Module.Finite.map _ _,fun k ↦ ?_⟩
    exact ⟨_,Submodule.subset_span (Set.mem_range_self k),compactRestriction_translate S y k⟩

def compactInclusion (S : Sections D X Y) (h : TrivialOverlap D) :
    finiteSpace K.subtype (operators Y) →ₗ[ℂ] compactModule S :=
  ((compactRestriction S).comp (finiteSpace K.subtype (operators Y)).subtype).codRestrict _
    fun y ↦ ⟨(compactRestriction_iff S y).mpr y.prop,compact_covariant (S := S) h y.val⟩

theorem compactInclusion_injective (S : Sections D X Y) (h : TrivialOverlap D) :
    Function.Injective (compactInclusion S h) :=
  fun _ _ e ↦ Subtype.ext (compactRestriction_injective S (congrArg Subtype.val e))

end BMSZ.Theory.LeviExtension
