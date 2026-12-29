import CombUnipotent.LeviExtension.BaseTranslation

/-! # Polynomial approximation on the compact coordinate image -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open MeasureTheory Module Analysis Analysis.OpenCell

variable {K : Type} [TopologicalSpace K] [CompactSpace K]

open Topology
variable {I : Type} (q : I → C(K,ℂ))

def values : C(K,I → ℂ) := ⟨fun k i ↦ q i k,continuous_pi fun i ↦ (q i).continuous⟩

def imageMap : C(K,Set.range (values q)) := ⟨_,(values q).continuous.rangeFactorization⟩

theorem image_quotient : IsQuotientMap (imageMap q) := by
  have hc := (imageMap q).continuous
  apply hc.isClosedMap.isQuotientMap hc
  exact Set.rangeFactorization_surjective

def polynomials := Algebra.adjoin ℂ (Set.range q)

def imageAlgebra (hs : ∀ f ∈ polynomials q, star f ∈ polynomials q) :
    StarSubalgebra ℂ C(Set.range (values q),ℂ) where
  toSubalgebra := (polynomials q).comap (ContinuousMap.compRightAlgHom ℂ ℂ (imageMap q))
  star_mem' := fun h ↦ hs _ h

omit [CompactSpace K] in
theorem separates (hs : ∀ f ∈ polynomials q, star f ∈ polynomials q) :
    (imageAlgebra q hs).SeparatesPoints := by
  intro x y h
  have hn : ∃ i, x.val i ≠ y.val i := by
    by_contra! hn
    exact h (Subtype.ext (funext hn))
  obtain ⟨i,hi⟩ := hn
  let g : C(Set.range (values q),ℂ) :=
    ⟨fun v ↦ v.val i,(continuous_apply i).comp continuous_subtypeVal⟩
  have hg : g ∈ imageAlgebra q hs :=
    show q i ∈ polynomials q from Algebra.subset_adjoin (Set.mem_range_self i)
  exact ⟨_,⟨g,hg,rfl⟩,hi⟩

theorem approximate (hs : ∀ f ∈ polynomials q, star f ∈ polynomials q) (f : C(K,ℂ))
    (h : ∀ x y, (∀ i, q i x = q i y) → f x = f y) :
    f ∈ closure (polynomials q : Set C(K,ℂ)) := by
  have : CompactSpace (Set.range (values q)) :=
    isCompact_iff_compactSpace.mp (isCompact_range (values q).continuous)
  have hf : Function.FactorsThrough f (imageMap q) :=
    fun x y e ↦ h x y (congrFun (congrArg Subtype.val e))
  let g := (image_quotient q).lift f hf
  have hg : g ∈ closure (imageAlgebra q hs : Set C(Set.range (values q),ℂ)) := by
    change g ∈ (imageAlgebra q hs).topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separates q hs)]
    exact StarSubalgebra.mem_top
  rw [← (image_quotient q).lift_comp f hf]
  let B := ContinuousMap.compRightAlgHom ℂ ℂ (imageMap q)
  let T := B ⁻¹' closure (polynomials q : Set C(K,ℂ))
  exact closure_minimal (t := T) (s := (imageAlgebra q hs : Set C(Set.range (values q),ℂ)))
    (fun u hm ↦ subset_closure (show B u ∈ polynomials q from hm))
    (isClosed_closure.preimage (ContinuousMap.compRightAlgHom_continuous ℂ ℂ (imageMap q))) hg

end BMSZ.Theory.LeviExtension.CompactBase
