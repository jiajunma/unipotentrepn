import CombUnipotent.Theory.GoodPacket

/-! # Transporting the closed span of group differences and the open quotient -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.StarExact
namespace CompareQuotient
variable {E F Y Z : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]

/-- With equal kernels the two open quotient presentations give mutually
inverse continuous maps, also on non-normable spaces. -/
theorem same_kernel (q : E →L[ℂ] Y) (p : E →L[ℂ] Z)
    (hq : Function.Surjective q) (ho : IsOpenMap q)
    (hp : Function.Surjective p) (hu : IsOpenMap p)
    (hk : q.ker = p.ker) :
    ∃ f : Y ≃L[ℂ] Z, ∀ x, f (q x) = p x := by
  obtain ⟨f,_,_,hf⟩ := through_open q.toLinearMap p.toLinearMap
    q.continuous hq ho p.continuous hp hu hk.le
  obtain ⟨g,_,_,hg⟩ := through_open p.toLinearMap q.toLinearMap
    p.continuous hp hu q.continuous hq ho hk.ge
  change ∀ x, f (q x) = p x at hf
  change ∀ x, g (p x) = q x at hg
  refine ⟨{ toLinearMap := f.toLinearMap
            invFun := g
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := f.continuous
            continuous_invFun := g.continuous },hf⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq y
    exact (congrArg g (hf x)).trans (hg x)
  · intro y
    obtain ⟨x,rfl⟩ := hp y
    exact (congrArg f (hg x)).trans (hf x)

variable [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  {H K : Type*} {a : H → E →L[ℂ] E} {b : K → F →L[ℂ] F}

theorem maps (u : E →L[ℂ] F) (j : H → K)
    (he : ∀ h x, u (a h x) = b (j h) (u x)) :
    Analysis.relations a ≤ (Analysis.relations b).comap u.toLinearMap := by
  apply Submodule.topologicalClosure_minimal _ _ ((relations_closed b).preimage u.continuous)
  rw [Submodule.span_le]
  rintro _ ⟨h,x,rfl⟩
  change u (a h x - x) ∈ Analysis.relations b
  rw [map_sub,he]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j h,u x,rfl⟩)

theorem iff_mem (i : E ≃L[ℂ] F) (j : H ≃ K)
    (he : ∀ h x, i (a h x) = b (j h) (i x)) (x) :
    x ∈ Analysis.relations a ↔ i x ∈ Analysis.relations b := by
  refine ⟨fun h ↦ maps i.toContinuousLinearMap j he h,fun h ↦ ?_⟩
  have hi (k : K) (y : F) : i.symm (b k y) = a (j.symm k) (i.symm y) := by
    apply i.injective
    rw [i.apply_symm_apply,he,j.apply_symm_apply,i.apply_symm_apply]
  have hh : i.symm (i x) ∈ Analysis.relations a := maps i.symm.toContinuousLinearMap j.symm hi h
  rwa [i.symm_apply_apply] at hh

theorem transport (i : E ≃L[ℂ] F) (j : H ≃ K)
    (he : ∀ h x, i (a h x) = b (j h) (i x)) (q : F →L[ℂ] Z)
    (ho : IsOpenMap q) (hs : Function.Surjective q) (hk : q.ker = Analysis.relations b) :
    ∃ f : (E ⧸ Analysis.relations a) ≃L[ℂ] Z, ∀ x, f ((Analysis.relations a).mkQ x) = q (i x) := by
  let N := Analysis.relations a
  refine same_kernel N.mkQL (q.comp i.toContinuousLinearMap) N.mkQ_surjective N.isOpenMap_mkQ
    (hs.comp i.surjective) (ho.comp i.isOpenMap) ?_
  change N.mkQ.ker = _
  rw [Submodule.ker_mkQ]
  ext x
  change x ∈ Analysis.relations a ↔ i x ∈ q.ker
  rw [hk]
  exact iff_mem i j he x

end CompareQuotient

end BMSZ.Theory
