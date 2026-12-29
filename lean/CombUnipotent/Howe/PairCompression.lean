import CombUnipotent.Howe.PairColumns

/-!
# Compression of the slices

Transpose into the second factor to test a functional on a dense span.
This uses simplicity of the factor itself. The continuous dual is never
assumed to be an irreducible representation.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair
open BMSZ.Howe InducedUnitary

variable {P : Pair} {N : Submodule ℂ P.W.V} {X U : Action P.source.G}
  {Y Z : Action P.target.G} {C : P.Column N}

namespace Slices
variable (b : P.Slices X Y)

def atVector (w : P.W.V) : (X.V →L[ℂ] ℂ) →ₗ[ℂ] Y.V := b.B.flip w

/-- Every closed linear subspace containing all values is the whole target. -/
theorem spans (hb : b.Nonzero) (sy : Y.Simple) {S : Submodule ℂ Y.V}
    (hc : IsClosed (S : Set Y.V)) (h : ∀ x w, b.B x w ∈ S) : S = ⊤ := by
  let T := Submodule.span ℂ {y | ∃ x w, b.B x w = y}
  have ht : T ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, w, rfl⟩
    exact h x w
  have hv (x w) : b.B x w ∈ T.topologicalClosure :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, w, rfl⟩)
  have hi (g) : T.topologicalClosure ≤ T.topologicalClosure.comap (Y.act g) := by
    refine T.topologicalClosure_minimal ?_ (T.isClosed_topologicalClosure.preimage (Y.cont g))
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, w, rfl⟩
    exact show Y.act g (b.B x w) ∈ T.topologicalClosure from b.target_act g x w ▸
      hv x (P.W.act (g, 1) w)
  rcases sy.2 _ T.isClosed_topologicalClosure (fun g _ h ↦ hi g h) with e | e
  · obtain ⟨x, w, hx⟩ := hb
    exact (hx (show b.B x w ∈ (⊥ : Submodule ℂ Y.V) from e ▸ hv x w)).elim
  exact top_unique (e ▸ T.topologicalClosure_minimal ht hc)

theorem separates [SeparatingDual ℂ Y.V] (hb : b.Nonzero) (sx : X.Simple)
    {L : X.V →L[ℂ] ℂ} (h : ∀ w, b.B L w = 0) : L = 0 := by
  have he : LinearMap.ker L.toLinearMap = ⊤ := by
    apply b.flip.spans (b.flip_nonzero hb) sx (isClosed_eq L.continuous continuous_const)
    intro M w
    change L (b.A M w) = 0
    exact (b.transpose L M w).symm.trans ((congrArg M (h w)).trans (map_zero M))
  exact ContinuousLinearMap.ext fun x ↦
    (show x ∈ LinearMap.ker L.toLinearMap from he.symm ▸ Submodule.mem_top)

theorem transfer_target {r : Y.V →L[ℂ] Y.V}
    (hr : ∀ y w, (r y, C.q w) ∈ orbitSpan fun g ↦ (Y.act g y, P.W.act (g, 1) w))
    (x w) : r (b.B x w) = b.B x (C.q w) := by
  let u : Y.V × P.W.V →ₗ[ℂ] Y.V := LinearMap.fst ℂ _ _
  let v := (b.B x).comp (LinearMap.snd ℂ Y.V P.W.V)
  have hc : IsClosed (u.eqLocus v : Set (Y.V × P.W.V)) :=
    isClosed_eq continuous_fst ((b.contB x).comp continuous_snd)
  exact orbitSpan_le hc (fun g ↦ (b.target_act g x w).symm) (hr (b.B x w) w)

theorem transfer_source [SeparatingDual ℂ Y.V] {e : X.V →L[ℂ] X.V}
    (he : ∀ x w, (e x, C.p w) ∈ orbitSpan fun h ↦ (X.act h x, P.W.act (1,h) w))
    (L : X.V →L[ℂ] ℂ) (w) : b.B (L.comp e) w = b.B L (C.p w) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro M
  rw [b.transpose,b.transpose,ContinuousLinearMap.comp_apply]
  exact congrArg L (b.flip.transfer_target (C := C.flip) he M w)

theorem same_source [SeparatingDual ℂ Z.V] [SeparatingDual ℂ Y.V]
    (a : P.Slices X Z) (hx : C.forward X)
    (ha : a.Nonzero) (sx : X.Simple) (hna : a.Kills N) {x}
    (h : b.B x C.v ≠ 0) : a.B x C.v ≠ 0 := by
  obtain ⟨e,_,he⟩ := hx
  intro h₀
  have hz : x.comp e = 0 := by
    apply a.separates ha sx
    intro w
    rw [a.transfer_source (C := C) he]
    exact cyclic_image (C.targetCyclic w) (a.B x) (a.contB x)
      (S := ⊥) (by simp) (fun _ h ↦ hna x h)
      (fun g ↦ by rw [a.target_act,h₀,map_zero]; exact Submodule.zero_mem _)
  apply h
  rw [← C.left,← b.transfer_source (C := C) he,hz,map_zero]
  rfl

theorem finite_column (hy : C.finiteTarget Y) :
    FiniteDimensional ℂ (LinearMap.range (b.atVector C.v)) := by
  obtain ⟨r,hf,hr⟩ := hy
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range r.toLinearMap)
  rintro _ ⟨x,rfl⟩
  exact ⟨b.B x C.v,(b.transfer_target (C := C) hr x C.v).trans (congrArg (b.B x) C.right)⟩

/-- The entire compressed target comes from that column. This gives the
opposite half of the cyclicity argument even before comparing two maps. -/
theorem target_range (hb : b.Nonzero) (sy : Y.Simple) (hn : b.Kills N)
    {r : Y.V →L[ℂ] Y.V} (hr : ∀ x w, r (b.B x w) = b.B x (C.q w))
    (hf : FiniteDimensional ℂ (LinearMap.range (b.atVector C.v))) :
    LinearMap.range r.toLinearMap = LinearMap.range (b.atVector C.v) := by
  let R := LinearMap.range (b.atVector C.v)
  have hc : IsClosed (R : Set Y.V) := R.isClosed_of_finiteDimensional
  have hh : R.comap r.toLinearMap = ⊤ := by
    apply b.spans hb sy (hc.preimage r.continuous)
    intro x w
    change r (b.B x w) ∈ R
    rw [hr]
    exact cyclic_image (C.sourceCyclic w) (b.B x) (b.contB x) hc
      (fun z hz ↦ by rw [show b.B x z = 0 from hn x hz]; exact R.zero_mem)
      (fun k ↦ ⟨x.comp (operators X k), (b.source_act k x C.v).symm⟩)
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact show y ∈ R.comap r.toLinearMap from hh.symm ▸ Submodule.mem_top
  rintro _ ⟨x, rfl⟩
  exact ⟨b.B x C.v, (hr x C.v).trans (congrArg (b.B x) C.right)⟩

end Slices
end BMSZ.Theory.GoodCoinvariant.Pair
