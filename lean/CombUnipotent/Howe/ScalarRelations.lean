import CombUnipotent.Analysis.NativePresentation
import CombUnipotent.Theory.GoodCoinvariantQuotient

/-!
# Coinvariants under a surjective change of the source group

The source can acquire an extra kernel. The projection on the
quotient must still be open and its kernel must be exactly the
closed span of the source differences.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant
open Analysis.SectionTen.InductionStep.ClassicalGroup

variable {G H K : Type} [Group G] [Group H] [Group K]
  {F : Action (G × H)} {A : Action (G × K)} {Y : Action G}

theorem cover_relations (φ : K →* H) (hs : Function.Surjective φ) :
    Analysis.relations (fun k ↦ right F (φ k)) = Analysis.relations (right F) := by
  unfold Analysis.relations
  congr 2
  ext x
  constructor
  · rintro ⟨k,u,rfl⟩
    exact ⟨φ k,u,rfl⟩
  rintro ⟨h,u,rfl⟩
  obtain ⟨k,rfl⟩ := hs h
  exact ⟨k,u,rfl⟩

theorem cover_coinvariants (φ : K →* H) (hs : Function.Surjective φ)
    (e : F.V ≃L[ℂ] A.V) (he : ∀ g k x, e (F.act (g,φ k) x) = A.act (g,k) (e x))
    (h : A.Coinvariants Y) : F.Coinvariants Y := by
  obtain ⟨q,hq,ho,hk,hg⟩ := h
  refine ⟨q.comp e.toContinuousLinearMap,hq.comp e.surjective,ho.comp e.isOpenMap,?_,?_⟩
  · have h := equiv_relations (fun k ↦ right F (φ k)) (right A) e (he 1)
    rw [cover_relations φ hs,relations,relations,← hk] at h
    exact h.symm
  intro g x
  have hw := he g 1 x
  rw [map_one] at hw
  exact (congrArg q hw).trans (hg g (e x))

theorem coinvariants_quotient (h : F.Coinvariants Y) : (quotient F).Quotient Y := by
  obtain ⟨q,hq,ho,hk,hg⟩ := h
  let N := Analysis.relations (right F)
  have hv : N ≤ q.toLinearMap.ker := (relations F).le.trans hk.symm.le
  let t : (F.V ⧸ N) →L[ℂ] Y.V :=
    ⟨N.liftQ q.toLinearMap hv,N.isQuotientMap_mkQ.continuous_iff.mpr q.continuous⟩
  refine ⟨t,?_,?_,IsOpenMap.of_comp N.continuous_mkQ N.mkQ_surjective ho⟩
  · intro g x
    obtain ⟨u,rfl⟩ := N.mkQ_surjective x
    exact hg g u
  intro y
  obtain ⟨x,rfl⟩ := hq y
  exact ⟨N.mkQ x,rfl⟩

end BMSZ.Theory.GoodCoinvariant
