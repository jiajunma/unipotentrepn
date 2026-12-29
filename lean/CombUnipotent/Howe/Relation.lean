import CombUnipotent.Howe.FirstDegree

/-!
# Invariant closed relations between simple actions

A proper invariant relation meeting both factors projects injectively
onto dense subspaces. Open quotient maps give a continuous isomorphism
directly. For general dense images, strictness must be supplied separately.
Compare the inverse comparison in RealCoveringGroup.Representations.Strictness.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant

variable {G : Type} [Group G] {X Y : Action G}

/-- A closed invariant linear relation with a nonzero value on each side. -/
structure Relation (X Y : Action G) where
  space : Submodule ℂ (X.V × Y.V)
  closed : IsClosed (space : Set (X.V × Y.V))
  stable : ∀ g x y, (x, y) ∈ space → (X.act g x, Y.act g y) ∈ space
  proper : space ≠ ⊤
  fst : ∃ x y, (x, y) ∈ space ∧ x ≠ 0
  snd : ∃ x y, (x, y) ∈ space ∧ y ≠ 0

namespace Relation
variable (R : Relation X Y)

def flip : Relation Y X where
  space := R.space.comap (LinearEquiv.prodComm ℂ Y.V X.V).toLinearMap
  closed := R.closed.preimage continuous_swap
  stable g y x h := R.stable g x y h
  proper h := R.proper (top_unique fun z _ ↦
    show (z.2, z.1) ∈ R.space.comap (LinearEquiv.prodComm ℂ Y.V X.V).toLinearMap from
      h.symm ▸ Submodule.mem_top)
  fst := by obtain ⟨x, y, h, hy⟩ := R.snd; exact ⟨y, x, h, hy⟩
  snd := by obtain ⟨x, y, h, hx⟩ := R.fst; exact ⟨y, x, h, hx⟩

theorem dense_first (sx : X.Simple) :
    DenseRange (fun v : R.space ↦ v.val.1) := by
  let S := R.space.map (LinearMap.fst ℂ X.V Y.V)
  have hi (g) : S.topologicalClosure ≤ S.topologicalClosure.comap (X.act g) := by
    refine S.topologicalClosure_minimal ?_ (S.isClosed_topologicalClosure.preimage (X.cont g))
    rintro _ ⟨⟨x, y⟩, h, rfl⟩
    exact S.le_topologicalClosure ⟨(X.act g x, Y.act g y), R.stable g x y h, rfl⟩
  have hS : S.topologicalClosure = ⊤ := by
    refine (sx.2 _ S.isClosed_topologicalClosure (fun g _ h ↦ hi g h)).resolve_left ?_
    obtain ⟨x, y, h, hx⟩ := R.fst
    exact fun e ↦ hx (show x ∈ (⊥ : Submodule ℂ X.V) from
      e ▸ (show x ∈ S.topologicalClosure from S.le_topologicalClosure ⟨(x, y), h, rfl⟩))
  exact (Submodule.dense_iff_topologicalClosure_eq_top.mpr hS).mono (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩)

theorem vertical (sx : X.Simple) (sy : Y.Simple) {y} (hy : (0, y) ∈ R.space) : y = 0 := by
  let S := R.space.comap (LinearMap.inr ℂ X.V Y.V)
  have hc : IsClosed (S : Set Y.V) := R.closed.preimage (continuous_const.prodMk continuous_id)
  have hi (g u) (h : u ∈ S) : Y.act g u ∈ S := by
    change (0, Y.act g u) ∈ R.space
    simpa only [map_zero] using R.stable g 0 u h
  rcases sy.2 S hc hi with e | e
  · exact show y ∈ (⊥ : Submodule ℂ Y.V) from e ▸ (show y ∈ S from hy)
  have hv (v) : (0, v) ∈ R.space := show v ∈ S from e.symm ▸ Submodule.mem_top
  apply False.elim
  apply R.proper
  apply top_unique
  rintro ⟨x, v⟩ _
  have hm : (x, 0) ∈ R.space := by
    have h : IsClosed {w : X.V | (w, (0 : Y.V)) ∈ R.space} :=
      R.closed.preimage (continuous_id.prodMk continuous_const)
    apply closure_minimal _ h (R.dense_first sx x)
    rintro _ ⟨z, rfl⟩
    have hp : (z.val.1 - 0, z.val.2 - z.val.2) ∈ R.space :=
      R.space.sub_mem z.prop (hv z.val.2)
    change (z.val.1, 0) ∈ R.space
    simpa only [sub_zero, sub_self] using hp
  simpa using R.space.add_mem hm (hv v)

theorem unique (sx : X.Simple) (sy : Y.Simple) {x y z}
    (h : (x, y) ∈ R.space) (h' : (x, z) ∈ R.space) : y = z := by
  apply sub_eq_zero.mp
  apply R.vertical sx sy
  simpa using R.space.sub_mem h h'

/-- A pair of continuous open surjections into the relation identifies
the spaces with their original topologies. -/
theorem of_open_maps (sx : X.Simple) (sy : Y.Simple) {E : Type*}
    [TopologicalSpace E] (f : E → X.V) (g : E → Y.V)
    (cf : Continuous f) (cg : Continuous g)
    (of' : IsOpenMap f) (og : IsOpenMap g)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ v, (f v, g v) ∈ R.space) :
    ∃ e : X.V ≃L[ℂ] Y.V, (∀ k x, e (X.act k x) = Y.act k (e x)) ∧
      ∀ x y, (x, y) ∈ R.space → e x = y := by
  obtain ⟨a, ha⟩ := hf.hasRightInverse
  obtain ⟨b, hb⟩ := hg.hasRightInverse
  let u := g ∘ a
  let v := f ∘ b
  have hu (x) : (x, u x) ∈ R.space := by
    have hz := h (a x)
    rw [ha x] at hz
    exact hz
  have hv (y) : (v y, y) ∈ R.space := by
    have hz := h (b y)
    rw [hb y] at hz
    exact hz
  have eu (x y) (hxy : (x, y) ∈ R.space) := R.unique sx sy (hu x) hxy
  have ev (y x) (hxy : (x, y) ∈ R.space) :
      v y = x := R.flip.unique sy sx (hv y) hxy
  have cu : Continuous u :=
    (of'.isQuotientMap cf hf).continuous_iff.mpr (cg.congr fun z ↦ (eu _ _ (h z)).symm)
  have cv : Continuous v :=
    (og.isQuotientMap cg hg).continuous_iff.mpr (cf.congr fun z ↦ (ev _ _ (h z)).symm)
  let e : X.V ≃L[ℂ] Y.V :=
    { toFun := u
      invFun := v
      left_inv := fun x ↦ ev _ _ (hu x)
      right_inv := fun y ↦ eu _ _ (hv y)
      map_add' := fun x y ↦ eu _ _ (R.space.add_mem (hu x) (hu y))
      map_smul' := fun c x ↦ eu _ _ (R.space.smul_mem c (hu x))
      continuous_toFun := cu
      continuous_invFun := cv }
  exact ⟨e, fun k x ↦ eu _ _ (R.stable k _ _ (hu x)), eu⟩

end Relation
end BMSZ.Theory.GoodCoinvariant
