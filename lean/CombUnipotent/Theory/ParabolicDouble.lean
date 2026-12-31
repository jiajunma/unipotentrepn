import CombUnipotent.Theory.ParabolicDirect

/-! # The double case without separation or restriction character hypotheses -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M R V : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}

open SmoothInduction CharacterSpace
open Orthogonal
variable {i : G →* T.G s z} {A : Stage} {w : Position C A s z}
variable {r : Sheet D (C.Residual xs s z)}
namespace BlockData

/-- On the residual side only the summand over one label is
used, even if the full restriction has two summands. -/
structure Double (p : Sheet D (C.Unip xs s z)) (r : Sheet D (C.Residual xs s z))
    (b : BlockData u e r.sub p.sub M (specialMap w)) where
  target : b.Summands w p
  det : DetSections u p r
  Z : Stage
  pos : Position C Z s (reduced xs s z)
  t : Z.G
  odd : Z.det t = -1
  real : ∀ g, det.χ (pos.group g) = Z.det g
  finite : ∀ v : C.Residual xs s z, (T.rep s (reduced xs s z) v.val).FiniteType
  ρ : r.sub → Action (SpecialGroup Z)
  mate : ∀ y, Action.Match (pull (outer t) (ρ y)) (ρ (r.system.conj y))
  choice : ∀ v : C.Residual xs s z, ∃ y, r.system.lies v y ∧
    Nonempty (Piece pos v.val (ρ y))
  ind : ∀ x y, b.Ordinary x y
  flag : ∀ x v y, r.system.lies v y →
    Restricted (specialMap w) (specialMap pos) (u.linear.rep x)
      (T.rep s (reduced xs s z) v.val) (ρ y)
      (T.rep s z (u.ind (x,v))) (ind x y).Y det.δ det.χ

namespace Double
variable {b : BlockData u e r.sub p.sub M (specialMap w)} (d : Double p r b)

omit hCharacterAdditive in
theorem residual (free : ∀ v, r.system.det v ≠ v)
    (v : C.Residual xs s z) (y : r.sub) (hy : r.system.lies v y) :
    Nonempty (Action.Match (pull (specialMap d.pos) (T.rep s (reduced xs s z) v.val)) (d.ρ y)) := by
  obtain ⟨y',hy',⟨m⟩⟩ := d.choice v
  obtain rfl := r.system.unique_below free hy hy'
  have eq := d.mate y
  rw [r.system.free_iff.mp free y] at eq
  exact ⟨m.whole (m.total (outer_apply _) d.odd v.property.irr (d.finite v) eq.symm)⟩

include d in
theorem cases (ht : twists (good xs s) s = 2)
    (hc : Connected D p.sub xs s z .I)
    (hr : Connected D r.sub (good xs s) s (reduced xs s z) .I) : TraceCases u := by
  refine .double ht p r hc hr (b.double d.target) ?_ d.det.models
  intro free x v y hy
  have hn : ∃ g, d.det.χ g = -1 :=
    ⟨d.pos.group d.t,(d.real _).trans d.odd⟩
  obtain ⟨eq⟩ := (d.flag x v y hy).intertwiner hn (d.residual free v y hy).some
  let o := d.ind x y
  exact (b.double d.target).by_iso ⟨o.B,o.Y,o.cw,o.ind,o.source⟩ rfl eq

end Double
end BlockData
end Langlands

end BMSZ.Theory
