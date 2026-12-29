import CombUnipotent.Howe.FirstDegree

/-!
# A joint map on the first surviving column

On this column the bilinear map identifies the two compressed spaces.
We test vanishing on the complete source and target by closed invariant
subspaces. No infinitesimal irreducibility assumption enters the argument.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair

open BMSZ.Howe

variable {P : Pair} {N : Submodule ℂ P.W.V} {X U : Action P.source.G}
  {Y Z : Action P.target.G} {C : P.Column N}

namespace Joint

variable (b : P.Joint X Y)

/-- Restrict a joint map to a vector of the oscillator. -/
def atVector (w : P.W.V) : X.V →ₗ[ℂ] Y.V := b.B.flip w

theorem separates (hb : b.Nonzero) (sx : X.Simple) {x : X.V}
    (h : ∀ w, b.B x w = 0) : x = 0 := by
  let K := LinearMap.ker b.B
  have hc : IsClosed (K : Set X.V) := by
    have he : (K : Set X.V) = ⋂ w, {z | b.B z w = 0} := by
      ext z
      simp only [K, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun e w ↦ LinearMap.congr_fun e w, fun a ↦ LinearMap.ext a⟩
    rw [he]
    exact isClosed_iInter fun w ↦ isClosed_eq (b.continuous_left w) continuous_const
  have hi (k z) (hz : z ∈ K) : X.act k z ∈ K := by
    apply LinearMap.ext
    intro w
    have e : b.B z = 0 := hz
    rw [← inv_inv k, ← b.source_act, e]
    rfl
  have hx : x ∈ K := LinearMap.ext h
  rcases sx.2 K hc hi with e | e
  · exact show x ∈ (⊥ : Submodule ℂ X.V) from e ▸ hx
  obtain ⟨z, w, hz⟩ := hb
  exact (hz (LinearMap.congr_fun (show b.B z = 0 from show z ∈ K from e.symm ▸ Submodule.mem_top) w)).elim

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

theorem transfer_source {e : Module.End ℂ X.V}
    (he : ∀ x w, (e x, C.p w) ∈ orbitSpan fun h ↦ (X.act h⁻¹ x, P.W.act (1, h) w))
    (x w) : b.B (e x) w = b.B x (C.p w) := by
  let u := (b.atVector w).comp (LinearMap.fst ℂ X.V P.W.V)
  let v := (b.B x).comp (LinearMap.snd ℂ X.V P.W.V)
  have hc : IsClosed (u.eqLocus v : Set (X.V × P.W.V)) :=
    isClosed_eq ((b.continuous_left w).comp continuous_fst)
      ((b.continuous_right x).comp continuous_snd)
  exact orbitSpan_le hc (fun h ↦ (b.source_act h x w).symm) (he x w)

theorem transfer_target {r : Y.V →L[ℂ] Y.V}
    (hr : ∀ y w, (r y, C.q w) ∈ orbitSpan fun g ↦ (Y.act g y, P.W.act (g, 1) w))
    (x w) : r (b.B x w) = b.B x (C.q w) := by
  let u : Y.V × P.W.V →ₗ[ℂ] Y.V := LinearMap.fst ℂ _ _
  let v := (b.B x).comp (LinearMap.snd ℂ Y.V P.W.V)
  have hc : IsClosed (u.eqLocus v : Set (Y.V × P.W.V)) :=
    isClosed_eq continuous_fst ((b.continuous_right x).comp continuous_snd)
  exact orbitSpan_le hc (fun g ↦ (b.target_act g x w).symm) (hr (b.B x w) w)

/-- The operator on the source is detected on the single column. -/
theorem detects_source (hb : b.Nonzero) (sx : X.Simple) (hn : b.Kills N)
    {e : Module.End ℂ X.V} (he : ∀ x w, b.B (e x) w = b.B x (C.p w)) (x) :
    b.B x C.v = 0 ↔ e x = 0 := by
  constructor
  · intro hx
    apply b.separates hb sx
    intro w
    rw [he]
    exact cyclic_image (C.targetCyclic w) (b.B x) (b.continuous_right x)
      (S := ⊥) (by simp) (fun _ h ↦ hn x h)
      (fun g ↦ by rw [b.target_act, hx, map_zero]; exact Submodule.zero_mem _)
  intro hx
  rw [← C.left, ← he, hx, map_zero]
  rfl

theorem finite_column {e : Module.End ℂ X.V} (hf : FiniteDimensional ℂ (LinearMap.range e))
    (he : ∀ x w, b.B (e x) w = b.B x (C.p w)) :
    FiniteDimensional ℂ (LinearMap.range (b.atVector C.v)) := by
  let f := b.atVector C.v
  have h : LinearMap.range f ≤ (LinearMap.range e).map f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e x, LinearMap.mem_range_self _ _, (he x C.v).trans (congrArg (b.B x) C.left)⟩
  exact Submodule.finiteDimensional_of_le h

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
    exact cyclic_image (C.sourceCyclic w) (b.B x) (b.continuous_right x) hc
      (fun z hz ↦ by rw [show b.B x z = 0 from hn x hz]; exact R.zero_mem)
      (fun k ↦ ⟨X.act k⁻¹ x, (b.source_act k x C.v).symm⟩)
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact show y ∈ R.comap r.toLinearMap from hh.symm ▸ Submodule.mem_top
  rintro _ ⟨x, rfl⟩
  exact ⟨b.B x C.v, (hr x C.v).trans (congrArg (b.B x) C.right)⟩

end Joint
end BMSZ.Theory.GoodCoinvariant.Pair
