import CombUnipotent.Theory.SectionTrace
import CombUnipotent.Theory.SectionDetModels

/-! # The full mixed orthogonal reduction from the genuine section geometry -/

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
    {G M : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {r : Sheet D (C.Residual xs s z)}

open SmoothInduction Orthogonal

/-- The actual restricted fibre and a summand of each inducing
representation. No isomorphism of the induced actions is assumed. -/
structure DoubleSections (u : AmbientInduction D C h z L)
    (p : Sheet D (C.Unip xs s z)) (r : Sheet D (C.Residual xs s z))
    (d : Branch u e (R := r.sub) p.system.lies M G) where
  det : DetSections u p r
  stage : Stage
  rows : stage.rows = good xs s
  pos : Position C stage s (reduced xs s z)
  real : ∀ g, det.χ (pos.group g) = stage.det g
  distinct : ∀ v : C.Residual xs s z, r.system.det v ≠ v →
    Separated pos v.val (r.system.det v).val
  ρ : r.sub → Action (SpecialGroup stage)
  piece : ∀ v y, r.system.lies v y → Piece pos v.val (ρ y)
  proj : d.reading.project = LinearMap.id
  ind : ∀ x y, d.Ordinary x y
  flag : ∀ x v y, r.system.lies v y →
    Restricted d.reading.subgroup (specialMap pos) (u.linear.rep x)
      (T.rep s (reduced xs s z) v.val) (ρ y)
      (T.rep s z (u.ind (x,v))) (ind x y).Y det.δ det.χ

namespace DoubleSections
variable {d : Branch u e (R := r.sub) p.system.lies M G} (a : DoubleSections u p r d)

include a
theorem model (ht : twists (good xs s) s = 2)
    (f : ∀ v, r.system.det v ≠ v)
    (x : L.model.U) (v : C.Residual xs s z) (y : r.sub) (hv : r.system.lies v y) :
    d.Model x v y := by
  have ht' : twists a.stage.rows s = 2 := by rw [a.rows,ht]
  obtain ⟨m⟩ := from_piece a.real ht' v.property.irr (a.distinct v (f v))
    (a.piece v y hv) (a.det.residual v) (a.flag x v y hv)
  exact d.by_iso (a.ind x y) a.proj m

theorem cases (ht : twists (good xs s) s = 2)
    (hc : Connected D p.sub xs s z .I)
    (hr : Connected D r.sub (good xs s) s (reduced xs s z) .I) :
    TraceCases u :=
  .double ht p r hc hr d (a.model ht) a.det.models

end DoubleSections
end Langlands

end BMSZ.Theory
