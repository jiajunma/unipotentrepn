import CombUnipotent.Howe.Graph
import CombUnipotent.Analysis.TensorMap

/-!
# From first degree to open quotients and the smooth graph

The open quotient argument uses only the topology given on the two
quotients. The general graph argument separates off the closed image and
open mapping statements for the smooth category.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant

open Analysis (CompletedTensor pureTensor)

/-- The projection case of strictness for the coefficient category.
It involves a single group, no oscillator and no theta lifts. -/
def Category.StrictProjections (C : Category) : Prop :=
  ∀ X ∈ C.cw, ∀ Y ∈ C.cw, ∀ L : Submodule ℂ (X.V × Y.V),
    IsClosed (L : Set (X.V × Y.V)) →
    (∀ g x y, (x, y) ∈ L → (X.act g x, Y.act g y) ∈ L) →
    DenseRange (fun z : L ↦ z.val.1) →
    Function.Surjective (fun z : L ↦ z.val.1) ∧ IsOpenMap (fun z : L ↦ z.val.1)

theorem Relation.isomorphic {C : Category} (s : C.StrictProjections) {X Y : Action C.G}
    (R : Relation X Y) (hx : X ∈ C.cw) (hy : Y ∈ C.cw)
    (sx : X.Simple) (sy : Y.Simple) : Isomorphic X Y := by
  obtain ⟨hf, of'⟩ := s X hx Y hy R.space R.closed R.stable (R.dense_first sx)
  obtain ⟨hg, og⟩ := s Y hy X hx R.flip.space R.flip.closed R.flip.stable (R.flip.dense_first sy)
  let f := fun z : R.space ↦ z.val.1
  let g := fun z : R.space ↦ z.val.2
  let t : R.space → R.flip.space := fun z ↦ ⟨z.val.swap, z.prop⟩
  let u : R.flip.space → R.space := fun z ↦ ⟨z.val.swap, z.prop⟩
  have ho : IsOpenMap t := by
    have hu : Continuous u := (continuous_swap.comp continuous_subtypeVal).subtype_mk _
    intro A ha
    have he : t '' A = u ⁻¹' A := by
      ext z
      exact ⟨fun ⟨x, hx, e⟩ ↦ e ▸ hx, fun h ↦ ⟨u z, h, rfl⟩⟩
    rw [he]
    exact ha.preimage hu
  have hs : Function.Surjective t := fun z ↦ ⟨u z, rfl⟩
  obtain ⟨e, he, _⟩ := R.of_open_maps sx sy f g continuous_subtypeVal.fst
    continuous_subtypeVal.snd of' (og.comp ho) hf (hg.comp hs) (fun z ↦ z.prop)
  exact ⟨e, he⟩

namespace Pair

variable {P : Pair} {X : Action P.source.G} {Y Z : Action P.target.G}

/-- Strong duality on the original objects, including both directions and
proportionality of all continuous joint maps. -/
theorem DegreeSpaces.howe (D : P.DegreeSpaces)
    (s : P.source.StrictProjections) (t : P.target.StrictProjections) : P.Howe where
  target := by
    rintro X Y Z ⟨hx, sx, hy, sy, b, hb⟩ ⟨_, _, hz, sz, a, ha⟩
    obtain ⟨R, _⟩ := b.target_relation D a hx sx hy hz hb ha
    exact R.isomorphic t hy hz sy sz
  source := by
    rintro X U Y ⟨hx, sx, hy, sy, b, hb⟩ ⟨hu, su, _, _, a, ha⟩
    obtain ⟨R⟩ := b.source_relation D a hx hu hy sy hb ha
    exact R.isomorphic s hx hu sx su
  multiplicity := fun hx sx hy sy b a hb ↦ D.multiplicity hx sx hy sy b a hb

/-- The full completed tensor with an open projection, prior to passing to
isomorphism classes. The source variable precedes the oscillator variable. -/
structure OpenJoint (P : Pair) (X : Action P.source.G) (Y : Action P.target.G) where
  map : CompletedTensor X.V P.W.V →L[ℂ] Y.V
  onto : Function.Surjective map
  openMap : IsOpenMap map
  equivariant : ∀ g h x w, map (pureTensor (X.act h x) (P.W.act (g, h) w)) =
    Y.act g (map (pureTensor x w))

namespace OpenJoint
variable (f : P.OpenJoint X Y)

def restrict : P.Joint X Y where
  B := CompletedTensor.pure.compr₂ f.map.toLinearMap
  continuous := f.map.continuous.comp Analysis.continuous_pureTensor
  equivariant := f.equivariant

theorem nonzero (sy : Y.Simple) : f.restrict.Nonzero := by
  by_contra hn
  have h : f.map = 0 := CompletedTensor.ext _ _ fun x w ↦
    Classical.byContradiction fun hx ↦ hn ⟨x, w, hx⟩
  have := sy.1
  obtain ⟨y, hy⟩ := exists_ne (0 : Y.V)
  obtain ⟨z, rfl⟩ := f.onto y
  exact hy (DFunLike.congr_fun h z)

/-- Open simple quotients have the same kernel, without using the
strictness theorem for arbitrary maps of smooth representations. -/
theorem compare (D : P.DegreeSpaces) (g : P.OpenJoint X Z)
    (hx : X ∈ P.source.cw) (sx : X.Simple) (hy : Y ∈ P.target.cw) (sy : Y.Simple)
    (hz : Z ∈ P.target.cw) (sz : Z.Simple) :
    ∃ e : Y.V ≃L[ℂ] Z.V, (∀ k y, e (Y.act k y) = Z.act k (e y)) ∧
      ∀ v, e (f.map v) = g.map v := by
  obtain ⟨R, hr⟩ := f.restrict.target_relation D g.restrict hx sx hy hz
    (f.nonzero sy) (g.nonzero sz)
  have h (v) : (f.map v, g.map v) ∈ R.space := by
    refine CompletedTensor.induct v (R.closed.preimage
      (f.map.continuous.prodMk g.map.continuous)) hr ?_
    intro x y h₁ h₂
    change (f.map (x + y), g.map (x + y)) ∈ R.space
    rw [map_add, map_add]
    exact R.space.add_mem h₁ h₂
  obtain ⟨e, he, h'⟩ := R.of_open_maps sy sz f.map g.map f.map.continuous g.map.continuous
    f.openMap g.openMap f.onto g.onto h
  exact ⟨e, he, fun v ↦ h' _ _ (h v)⟩

theorem proportional (D : P.DegreeSpaces) (g : P.OpenJoint X Y)
    (hx : X ∈ P.source.cw) (sx : X.Simple) (hy : Y ∈ P.target.cw) (sy : Y.Simple) :
    ∃ c : ℂ, g.map = c • f.map := by
  obtain ⟨c, hc⟩ := D.multiplicity hx sx hy sy f.restrict g.restrict (f.nonzero sy)
  exact ⟨c, CompletedTensor.ext _ _ hc⟩

end OpenJoint
end Pair
end BMSZ.Theory.GoodCoinvariant
