import CombUnipotent.Howe.CharacterHalf

/-! # The split, genuine and quaternionic principal series on their own groups -/

noncomputable section
namespace BMSZ.Theory.FinePure
open Orbit Counting Counting.BlockSigns
open Analysis (Kind)
open Analysis.SectionTen.InductionStep ClassicalGroup
open Counting.Continuation Langlands CharacterSpace
open Orthogonal (SpecialGroup)
open InducedUnitary (operators)
open FineMatrix.Native (full)
open scoped Classical

variable {D : LocalData} {P : WallProduct} {q : Standards P}
    {M J : Type} [Group M] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {a : Bad.PAP (badDiagram h) s}

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {r : SmallStandards D q J M G} {Y Z : Action G}

/-- Reconstruct the split model with the actual Levi action and its given
open quotient. Only the full series needs an inducing expansion. -/
def splitOfLeviTests (t : Setup r.p.target xs s)
    (c : Category r.p.target) (len : r.p.target.category.FiniteLength)
    (ad : r.p.target.Additive) (i : r.p.target.Independent) (hp : r.p.Formula)
    (test : ∀ j, r.p.transfer (r.linear.expand (r.ev (q.linear j))) =
      r.bad.expand (P.b.irr.repr (P.b.ev (q.small j))))
    (U : GLPrincipal.Stages h a Y Z)
    (geometry : FineMaximal.Geometry t.model t.frame t.order t.twist.phase U)
    (μ : letI := U.group; M ≃* U.H)
    (hy : Y ∈ r.p.target.cw) (ind : (source U μ, Y) ∈ r.p.models)
    {w : J →₀ ℂ} (hx : r.p.source.trace (source U μ) = r.linear.expand w) :
    Split t (r.bad.chartOfTraces ad i c len) h a Z where
  full := Y
  member := by
    refine ⟨hy, ?_⟩
    rw [r.expansion_of_tests i hp test ind hx, r.bad.outsideMultiplicity_expand ad i c.closed]
  stages := U
  geometry := geometry

/-- The principal comparison supplies a unique positive-degree label.
Its identification with a Cartan parameter still uses the Vogan condition. -/
theorem Split.quotient_and_fine {A : CharacterSpace G} {I : Type} {b : A.Block I}
    {t : Setup A xs s} {c : b.Chart} (d : Split t c h a Z)
    (len : A.category.FiniteLength) :
    (∃ w, A.Filtration b.π Z w) ∧
    (∃! j, (d.series.comparison len).carries j) ∧
    ∀ (B : SplitX s (nb xs s)) (view : I → B.target), d.series.Vogan B view →
      ∃ j, (d.series.comparison len).carries j ∧ view j = B.X (SplitX.parameter h a) := by
  obtain ⟨j, hj⟩ := (d.series.comparison len).exists_fine
  exact ⟨d.series.quotient_series len, ⟨j, hj, fun _ hk ↦ (d.series.comparison len).unique hk hj⟩,
    fun _ _ hv ↦ d.series.fine len hv⟩

end

variable {S : Stage} {d : S.toClassicalGroup.CoverData}
    {T : Tower} {C : Charts T} {B : GoodTower.Atlas T}

section
variable {r : SmallStandards D q J M (SpecialGroup S)}
    {Y Z : Action (SpecialGroup S)}

/-- On the ordinary rows of the bad factor use the very extension test
which supplied compact regularity in FineCW.ordinary. -/
theorem ordinary_series (v : Position C S (BadGroup.kind s) (BadGroup.sign xs s))
    (reg : v.SmoothBlock) (hs : s = .B ∨ s = .C ∨ s = .D)
    (m : ∀ X, X ∈ (B _ _).cw ↔ CasselmanWallach d (operators (pull v.group.toMonoidHom X)))
    (cw : ∀ X ∈ r.p.target.cw, FineCW.extension v X ∈ (B _ _).cw)
    (c : Category r.p.target) (ad : r.p.target.Additive) (i : r.p.target.Independent)
    (hp : r.p.Formula) (test : ∀ j, r.p.transfer (r.linear.expand (r.ev (q.linear j))) =
      r.bad.expand (P.b.irr.repr (P.b.ev (q.small j))))
    (U : GLPrincipal.Stages h a Y Z)
    (geometry : let t := FineCW.ordinary B v reg hs r.p.target cw; FineMaximal.Geometry t.model t.frame t.order t.twist.phase U)
    (μ : letI := U.group; M ≃* U.H)
    (hy : Y ∈ r.p.target.cw) (ind : (source U μ, Y) ∈ r.p.models)
    {w : J →₀ ℂ} (hx : r.p.source.trace (source U μ) = r.linear.expand w) :
    ∃ z, r.p.target.Filtration r.bad.π Z z := by
  have l := finite_of_ordinary (B := B) (u := v) hs m c cw
  let t := FineCW.ordinary B v reg hs r.p.target cw
  let b := splitOfLeviTests (r := r) t c l ad i hp test U geometry μ hy ind hx
  exact (b.quotient_and_fine l).1

end

variable {r : SmallStandards D q J M S.G} {Y Z : Action S.G}

set_option maxHeartbeats 1000000 in
/-- At the metaplectic row use the positive-frame model and the given
compact phase on the full covering group. -/
theorem genuine_series {h : DualOrbit xs (root .M)} {a : Bad.PAP (badDiagram h) .M}
    (v : Position C S .M (BadGroup.sign xs .M)) (reg : v.SmoothBlock)
    (d : S.toClassicalGroup.CoverData)
    (α : (full S.toClassicalGroup).parabolic (Setup.positiveFrame v) (order xs .M) →* ℂ)
    (phase : FinePhase.Checks S.toClassicalGroup d (Setup.positiveFrame v) (order xs .M) α)
    (m : ∀ X, X ∈ (B _ _).cw ↔ CasselmanWallach d (operators (pull v.group.toMonoidHom X)))
    (cw : ∀ X ∈ r.p.target.cw, FineCW.inChart v X ∈ (B _ _).cw)
    (c : Category r.p.target) (ad : r.p.target.Additive) (i : r.p.target.Independent)
    (hp : r.p.Formula) (test : ∀ j, r.p.transfer (r.linear.expand (r.ev (q.linear j))) =
      r.bad.expand (P.b.irr.repr (P.b.ev (q.small j))))
    (U : GLPrincipal.Stages h a Y Z)
    (geometry : let t := FineCW.genuine B v reg d α phase r.p.target cw; FineMaximal.Geometry t.model t.frame t.order t.twist.phase U)
    (μ : letI := U.group; M ≃* U.H)
    (hy : Y ∈ r.p.target.cw) (ind : (source U μ, Y) ∈ r.p.models)
    {w : J →₀ ℂ} (hx : r.p.source.trace (source U μ) = r.linear.expand w) :
    ∃ z, r.p.target.Filtration r.bad.π Z z := by
  have l := finite_of_inChart (B := B) (u := v) m c cw
  let t := FineCW.genuine B v reg d α phase r.p.target cw
  let b := splitOfLeviTests (r := r) t c l ad i hp test U geometry μ hy ind hx
  exact (b.quotient_and_fine l).1

/-- For the singleton inducing action of the quaternionic branch, the
normalized formula and the standard tests give the entire target expansion. -/
theorem quaternionic_series
    (m : ∀ X, X ∈ r.p.target.cw ↔ CasselmanWallach d (operators X))
    (ad : r.p.target.Additive) (i : r.p.target.Independent)
    (hp : r.p.Formula) (test : ∀ j, r.p.transfer (r.linear.expand (r.ev (q.linear j))) =
      r.bad.expand (P.b.irr.repr (P.b.ev (q.small j))))
    (j : J) (ind : (r.linear.π j, Y) ∈ r.p.models) (hy : Y ∈ r.p.target.cw) :
    ∃ w, r.p.target.Filtration r.bad.π Y w ∧
      complexify w = P.b.irr.repr (r.transfer (Finsupp.single j 1)) := by
  have k := category_of_real_chart r.p.target d (MulEquiv.refl _) m
  have l := finite_of_real_chart r.p.target d (MulEquiv.refl _) m
  have e : r.p.source.trace (r.linear.π j) = r.linear.expand (Finsupp.single j 1) := by
    rw [r.linear.single, one_smul]
  exact r.bad.filtration_of_trace ad i k.closed (l Y hy) hy (r.expansion_of_tests i hp test ind e)

end BMSZ.Theory.FinePure
