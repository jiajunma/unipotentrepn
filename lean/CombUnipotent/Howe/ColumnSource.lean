import CombUnipotent.Howe.ColumnJoint

/-!
# A common oscillator map determines the source graph

For an actual finite-dimensional member a closed irreducible relation
is the graph of a topological isomorphism. Only one side must be known
to be finite-dimensional.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant
open BMSZ.Howe

variable {G : Type} [Group G] {X Y : Action G}

theorem Relation.isomorphic_finite (R : Relation X Y) (sx : X.Simple)
    (sy : Y.Simple) [FiniteDimensional ℂ X.V] :
    ∃ e : X.V ≃L[ℂ] Y.V, (∀ g x, e (X.act g x) = Y.act g (e x)) ∧
      ∀ x, (x,e x) ∈ R.space := by
  let f := (LinearMap.fst ℂ X.V Y.V).comp R.space.subtype
  let h := (LinearMap.snd ℂ X.V Y.V).comp R.space.subtype
  have hf : Function.Injective f := by
    intro u v he
    exact Subtype.ext (Prod.ext he (R.unique sx sy u.prop
      (show (u.val.1,v.val.2) ∈ R.space by rw [show u.val.1 = v.val.1 from he]; exact v.prop)))
  have := FiniteDimensional.of_injective f hf
  have fs : Function.Surjective f := by
    intro x
    have hx : x ∈ closure (Set.range f) := R.dense_first sx x
    change x ∈ closure (LinearMap.range f : Set X.V) at hx
    rwa [(LinearMap.range f).isClosed_of_finiteDimensional.closure_eq] at hx
  have hs : Function.Surjective h := by
    intro y
    have hy : y ∈ closure (Set.range h) := by
      refine closure_mono ?_ (R.flip.dense_first sy y)
      rintro _ ⟨z,rfl⟩
      exact ⟨⟨z.val.swap,z.prop⟩,rfl⟩
    change y ∈ closure (LinearMap.range h : Set Y.V) at hy
    rwa [(LinearMap.range h).isClosed_of_finiteDimensional.closure_eq] at hy
  have := FiniteDimensional.of_surjective h hs
  have hh : Function.Injective h := by
    intro u v he
    have e : u.val.2 = v.val.2 := he
    have hu : (u.val.2,u.val.1) ∈ R.flip.space := u.prop
    have hv : (u.val.2,v.val.1) ∈ R.flip.space := e.symm ▸
      (show (v.val.2,v.val.1) ∈ R.flip.space from v.prop)
    exact Subtype.ext (Prod.ext (R.flip.unique sy sx hu hv) e)
  let a := LinearEquiv.ofBijective f ⟨hf,fs⟩
  let b := LinearEquiv.ofBijective h ⟨hh,hs⟩
  let e := (a.symm.trans b).toContinuousLinearEquiv
  have he (x) : (x,e x) ∈ R.space := by
    change (x,(a.symm x).val.2) ∈ R.space
    have eq : (a.symm x).val.1 = x := a.apply_symm_apply x
    have hz : ((a.symm x).val.1,(a.symm x).val.2) ∈ R.space := (a.symm x).prop
    rwa [eq] at hz
  exact ⟨e,fun g x ↦ R.unique sx sy (he _) (R.stable g _ _ (he x)),he⟩

namespace Pair.Joint

variable {P : Pair} {X U : Action P.source.G} {Y : Action P.target.G}
  (b : P.Joint X Y) (a : P.Joint U Y)

/-- The full equalizer is recorded so that the resulting isomorphism
compares the particular bilinear maps, including their normalizations. -/
theorem source_equalizer {x : X.V} {u : U.V} {v : P.W.V}
    (hn : b.B x v ≠ 0) (hu : b.B x = a.B u) :
    ∃ R : Relation X U, ∀ y z, (y,z) ∈ R.space ↔ b.B y = a.B z := by
  let D := (b.B.comp (LinearMap.fst ℂ X.V U.V)).eqLocus
    (a.B.comp (LinearMap.snd ℂ X.V U.V))
  have he (y z) : (y,z) ∈ D ↔ b.B y = a.B z := Iff.rfl
  refine ⟨⟨D,?_,?_,?_,⟨x,u,hu,?_⟩,⟨x,u,hu,?_⟩⟩,he⟩
  · have hd : (D : Set (X.V × U.V)) = ⋂ w, {z | b.B z.1 w = a.B z.2 w} := by
      ext z
      rw [Set.mem_iInter]
      exact (he z.1 z.2).trans LinearMap.ext_iff
    rw [hd]
    exact isClosed_iInter fun w ↦ isClosed_eq ((b.continuous_left w).comp continuous_fst)
      ((a.continuous_left w).comp continuous_snd)
  · intro g y z h
    apply (he _ _).mpr
    ext w
    rw [← inv_inv g,← b.source_act,← a.source_act,(he y z).mp h]
  · intro h
    have e := (he x 0).mp (h.symm ▸ Submodule.mem_top)
    exact hn (by rw [e,map_zero]; rfl)
  · intro h
    exact hn (by rw [h,map_zero]; rfl)
  intro h
  exact hn (by rw [hu,h,map_zero]; rfl)

end Pair.Joint
end BMSZ.Theory.GoodCoinvariant
