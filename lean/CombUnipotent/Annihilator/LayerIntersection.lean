import CombUnipotent.Annihilator.LayerKernel

/-! # Simple quotients and intersections of kernels
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R} {U V : Submodule ℂ M.V} {W : Submodule ℂ M.V}

/-- A stable subspace not contained in the kernel maps onto a simple quotient. -/
theorem onto (f : Factor M N U V) (hs : N.Simple) (h : W ≤ V)
    (hw : ∀ a, ∀ v ∈ W, M.d a v ∈ W) (hn : ¬ W ≤ U) :
    Function.Surjective (f.q.comp (Submodule.inclusion h)) := by
  let g := f.q.comp (Submodule.inclusion h)
  have ha : ∀ a, ∀ v ∈ LinearMap.range g, N.d a v ∈ LinearMap.range g := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨⟨_, hw a x x.property⟩, f.action a (Submodule.inclusion h x)⟩
  rcases hs.2 (LinearMap.range g) ha with h0 | ht
  · exfalso
    apply hn
    intro v hv
    apply (f.kernel (Submodule.inclusion h ⟨v, hv⟩)).mp
    exact (Submodule.mem_bot (R := ℂ) (M := N.V)).mp (h0.le (show g ⟨v, hv⟩ ∈ LinearMap.range g from ⟨_, rfl⟩))
  · exact LinearMap.range_eq_top.mp ht

/-- Restrict the quotient to a competing stable subspace. Its kernel is
the intersection of the two original subspaces. -/
def restrictFactor (f : Factor M N U V) (hs : N.Simple) (h : W ≤ V)
    (hw : ∀ a, ∀ v ∈ W, M.d a v ∈ W) (hn : ¬ W ≤ U) :
    Factor M N (U ⊓ W) W where
  stable a v := hw a v v.property
  q := f.q.comp (Submodule.inclusion h)
  surj := onto f hs h hw hn
  kernel v := (f.kernel (Submodule.inclusion h v)).trans
    ⟨fun hu ↦ ⟨hu, v.property⟩, fun hh ↦ hh.1⟩
  action a v := f.action a (Submodule.inclusion h v)

theorem cover (f : Factor M N U V) (hs : N.Simple) (h : W ≤ V)
    (hw : ∀ a, ∀ v ∈ W, M.d a v ∈ W) (hn : ¬ W ≤ U) :
    V ≤ U ⊔ W := by
  intro x hx
  let v : V := ⟨x, hx⟩
  obtain ⟨y, hy⟩ := onto f hs h hw hn (f.q v)
  let z := Submodule.inclusion h y
  have he : f.q z = f.q v := hy
  have hu := (f.kernel (v - z)).mp (by rw [map_sub, he, sub_self])
  exact Submodule.mem_sup.mpr ⟨x - y.val, hu, y.val, y.property, sub_add_cancel _ _⟩

/-- The kernels of simple quotients of a common subspace are maximal. -/
theorem nested {P : Fibre R} (f : Factor M N U V) (g : Factor M P W V)
    (hs : N.Simple) (hp : P.Simple) (hw : W ≤ V) (hu : U ≤ W) : U = W := by
  by_contra hn
  have hne : ¬ W ≤ U := fun h ↦ hn (le_antisymm hu h)
  have h := cover f hs hw (kernel_stable g hw) hne
  exact proper g hp.1 (h.trans (sup_le hu le_rfl))

end BMSZ.Counting.Continuation.AV.Composition
