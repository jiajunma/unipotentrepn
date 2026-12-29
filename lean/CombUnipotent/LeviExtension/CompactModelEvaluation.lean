import CombUnipotent.LeviExtension.CompactModelBasic
import CombUnipotent.LeviExtension.CompactModelTypes

/-! # Evaluation of a compact intertwiner at the identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open FineExterior

variable (S : Sections D X Y)

def compactAtOne (h : TrivialOverlap D) (T : Action K) : Hom K.subtype T Y →ₗ[ℂ] compactWeights S T where
  toFun f := ⟨(value S 1).comp f.val,by
    intro q k e v
    change S.realize (f.val (T.act k v)) 1 = X.act (S.levi q) (S.realize (f.val v) 1)
    rw [mem.mp f.prop]
    exact compact_eval_overlap S q k e (h q k e) (f.val v)⟩
  map_add' f g := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    exact map_add (value S 1) (f.val v) (g.val v)
  map_smul' c f := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    exact map_smul (value S 1) c (f.val v)

variable (h : TrivialOverlap D) (T : Action K)

theorem compactAtOne_apply (f : Hom K.subtype T Y) (v : T.V) (k : K) :
    (compactAtOne S h T f).val (T.act k v) = S.realize (f.val v) k := by
  change S.realize (f.val (T.act k v)) 1 = _
  rw [mem.mp f.prop]
  exact compact_eval_translate S _ k

theorem compactAtOne_injective : Function.Injective (compactAtOne S h T) := by
  apply (injective_iff_map_eq_zero (compactAtOne S h T)).mpr
  intro f hf
  have hu : f.val.toLinearMap = 0 := compact_eval_kernel S T.act f.val.toLinearMap
    (mem.mp f.prop) (fun v ↦ congrArg (fun p : compactWeights S T ↦ p.val v) hf)
  exact Subtype.ext (ContinuousLinearMap.ext (fun v ↦ LinearMap.congr_fun hu v))

include h in
/-- Finite multiplicity needs just the inclusion, independently of
the surjectivity of the compact realization. -/
theorem compact_multiplicity (ht : FiniteDimensional ℂ (compactWeights S T)) :
    FiniteDimensional ℂ (Hom K.subtype T Y) :=
  FiniteDimensional.of_injective _ (compactAtOne_injective S h T)

end BMSZ.Theory.LeviExtension
