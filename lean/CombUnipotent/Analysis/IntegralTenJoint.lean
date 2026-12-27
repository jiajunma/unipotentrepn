import CombUnipotent.Analysis.IntegralTenDuality
import CombUnipotent.Analysis.IntegralTenSubquotient

/-! # Maximal subrepresentations from the joint Howe statement -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {H : Type*} {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {L : G → E →L[ℂ] E} {N : H → E →L[ℂ] E}

def asWhole (t : G →* (X →L[ℂ] X)) : X ≃L[ℂ] (whole t).val where
  toFun x := ⟨x,trivial⟩
  invFun x := x.val
  left_inv _x := rfl
  right_inv _x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtypeVal

variable [IsTopologicalAddGroup X] {q : E →L[ℂ] X}
  (ho : IsOpenMap q) (hq : Function.Surjective q)
  (he : ∀ g x, q (L g x) = t g (q x)) (hi : ∀ h x, q (N h x) = q x)

def mapTo (S : Invariant t) (q : E →L[ℂ] X) : E →L[ℂ] Layer (whole t) S :=
  (over (whole t) S).mkQL.comp ((asWhole t).toContinuousLinearMap.comp q)

omit [IsTopologicalAddGroup X] in
theorem mapTo_zero (S : Invariant t) (x : E) : mapTo S q x = 0 ↔ q x ∈ S.val :=
  Submodule.Quotient.mk_eq_zero _

include ho hq he hi in
theorem joint_maximal {S : Invariant t} (hs : MaximalIn (whole t) S) :
    Joint L N (onLayer (whole t) S) (mapTo S q) := by
  let M := whole t
  have := over_closed M S
  refine ⟨inferInstanceAs (T2Space (M.val ⧸ over M S)),
    (over M S).mkQ_surjective.comp ((asWhole t).surjective.comp hq),
    (over M S).isOpenMap_mkQ.comp ((asWhole t).toHomeomorph.isOpenMap.comp ho),
    fun h ↦ ?_,fun g x ↦ ?_,fun h x ↦ ?_⟩
  · apply (proper_iff.mp hs.1)
    rw [eq_top_iff]
    intro y _
    obtain ⟨x,rfl⟩ := hq y
    exact (mapTo_zero S x).mp (DFunLike.congr_fun h x)
  · change (over M S).mkQ (asWhole t (q (L g x))) = _
    rw [he]
    rfl
  · simp only [mapTo,ContinuousLinearMap.comp_apply,hi]

include ho hq he hi in
theorem Duality.howe (h : Duality L N) : Howe t := by
  have le (S T : Invariant t) (hS : MaximalIn (whole t) S) (hT : MaximalIn (whole t) T) :
      S ≤ T := by
    intro y hy
    obtain ⟨x,rfl⟩ := hq y
    exact (mapTo_zero T x).mp (h.kernel_le (simple _ _ hS) (simple _ _ hT)
      (joint_maximal ho hq he hi hS) (joint_maximal ho hq he hi hT) ((mapTo_zero S x).mpr hy))
  exact fun S T hS hT ↦ le_antisymm (le S T hS hT) (le T S hT hS)

end InductionStep

end BMSZ.Analysis.SectionTen
