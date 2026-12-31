import CombUnipotent.Theory.SectionMaximal
import CombUnipotent.Theory.SectionDouble
import CombUnipotent.Theory.DistributionProject

/-! # Read the first very even block directly from the two-coset restriction -/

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
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {G M : Type} [Group G] [Group M]
    {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}

open SmoothInduction CharacterSpace

/-- Ordinary induction on the connected group, with the same Levi
and a half-dimensional isotropic flag in the full group. -/
structure OrientedSections (u : AmbientInduction D C h z L)
    (p : Sheet D (C.Unip xs s z)) (a : p.system.Oriented)
    (d : Branch u e (R := C.Residual xs s z)
      (fun x (y : {y // a.first y}) ↦ p.system.lies x y.val) M G) where
  δ : T.G s z →* ℂ
  χ : T.G s (reduced xs s z) →* ℂ
  t : T.G s z
  odd : δ t = -1
  f : G →* G
  conjugate : ∀ x, d.reading.subgroup (f x) = t * d.reading.subgroup x * t⁻¹
  stable : ∀ W ∈ d.p.target.cw, pull f W ∈ d.p.target.cw
  proj : d.reading.project = projector d.basis d.hx d.reading.closed
  ind : ∀ x v, d.Ordinary x v
  flag : ∀ x v, Restricted d.reading.subgroup (MonoidHom.id _) (u.linear.rep x)
    (T.rep s (reduced xs s z) v.val) (T.rep s (reduced xs s z) v.val)
    (T.rep s z (u.ind (x,v))) (ind x v).Y δ χ
  maximal : ∀ x v, (flag x v).Half

namespace OrientedSections
variable {d : Branch u e (R := C.Residual xs s z)
      (fun x (y : {y // a.first y}) ↦ p.system.lies x y.val) M G} (j : OrientedSections u p a d)

theorem model (dis : d.basis.DisjointPull j.f)
    (x : L.model.U) (v : C.Residual xs s z)
    (len : GoodCoinvariant.Length d.p.target.category (j.ind x v).Y) :
    d.Model x v v := by
  let o := j.ind x v
  let R := j.flag x v
  let := R.gTop
  let := R.hTop
  have onto : Function.Surjective j.f := R.kernel.conj_onto j.conjugate
  obtain ⟨m⟩ := R.sequence (j.maximal x v) j.odd j.conjugate
  refine ⟨o.V,o.Y,o.model,o.source,?_⟩
  rw [Reading.trace,j.proj]
  exact d.basis.select d.hx d.reading.closed j.f onto j.stable dis len
    (d.reading.member _ (u.cw _)) o.cw m (d.tests.actual d.hp o.model o.source)

theorem cases (ht : TwoOrbits xs s)
    (hc : Connected D {y // a.first y} xs s z .I)
    (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
    (dis : d.basis.DisjointPull j.f)
    (len : ∀ x v, GoodCoinvariant.Length d.p.target.category (j.ind x v).Y) : TraceCases u :=
  .oriented ht p a hc hr d (fun x v ↦ j.model dis x v (len x v))

end OrientedSections
end Langlands

end BMSZ.Theory
