import CombUnipotent.Theory.FinePureNative
import CombUnipotent.Theory.FinePureSeries

/-! # Recognize the full series using its actual inducing action -/

noncomputable section

namespace BMSZ.Theory.FinePure
open BMSZ.Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
open Counting Counting.BlockSigns
open scoped Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : CharacterSpace G}
    {xs : DualPart} {s : Analysis.Kind} {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {Y Z : Action G}

open Analysis (Kind)
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation Langlands CharacterSpace
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {P : WallProduct} {q : Standards P}
    {M J : Type} [Group M] {r : SmallStandards D q J M G}
    {t : Setup r.p.target xs s}

/-- The ambient category is independent of the signs and of both
induction stages. -/
structure Category (A : CharacterSpace G) : Prop where
  closed : A.ClosedUnderSubobjects
  quotient : ∀ {U V W : Action G}, UnitaryLift.ShortExact U V W → V ∈ A.cw → W ∈ A.cw

def Category.chart (r : SmallStandards D q J M G) (c : Category r.p.target)
    (len : r.p.target.category.FiniteLength) :
    r.bad.Chart :=
  r.bad.characterChart r.tgt c.closed len c.quotient

/-- The actual inducing action on the full series side, in the Levi
coordinates used for normalized transfer on the wall. -/
def source (U : GLPrincipal.Stages h a Y Z) (μ : letI := U.group; M ≃* U.H) : Action M :=
  letI := U.group
  pull μ.toMonoidHom (GLUnitary.twist U.u U.τ U.X)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem inChart (c : Category r.p.target)
    (len : r.p.target.category.FiniteLength) (hy : Y ∈ r.p.target.cw)
    {X : Action M} (ind : (X,Y) ∈ r.p.models)
    {w : J →₀ ℂ} (hx : r.p.source.trace X = r.linear.expand w) :
    Y ∈ (c.chart r len).objects := by
  apply r.bad.object_of_expansion r.tgt c.closed len c.quotient hy
    (v := P.b.irr.repr (r.transfer w))
  rw [← r.first_eq,← hx,Parabolic.transfer_trace r.registered ind]

/-- A single Levi expansion gives chart membership for the *full*
series and hence both compact models. No expansion is requested
for the kernel or the quotient. -/
def ofLevi (t : Setup r.p.target xs s) (c : Category r.p.target)
    (len : r.p.target.category.FiniteLength)
    (U : GLPrincipal.Stages h a Y Z)
    (geometry : FineMaximal.Geometry t.model t.frame t.order t.twist.phase U)
    (μ : letI := U.group; M ≃* U.H)
    (hy : Y ∈ r.p.target.cw) (ind : (source U μ,Y) ∈ r.p.models)
    {w : J →₀ ℂ} (hx : r.p.source.trace (source U μ) = r.linear.expand w) :
    Split t (c.chart r len) h a Z :=
  ⟨Y,inChart c len hy ind hx,U,geometry⟩

end BMSZ.Theory.FinePure
