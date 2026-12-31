import CombUnipotent.Theory.GeneralLinearDeckTensor

/-! # Compact sections for the quotient Levi and the genuine sign after induction -/

noncomputable section

namespace BMSZ.Theory.MetaplecticLevi
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate
open Analysis.SectionTen.InductionStep Analysis.Symplectic.Two UnitaryLift
open GoodUnitary (Slots)

open Analysis (CompletedTensor pureTensor)

variable {T : Tower} {C : Charts T} {S : Stage} {z : Signs}
  {u : Position C S .M z} {d : S.toClassicalGroup.CoverData}
  {L : A.Linear} {F : GLUnitary.Family L} {hr : L.quaternionic = false}
  {x : L.model.U} {y : C.Unip S.rows .M z}
  {G : Type} [Group G] [TopologicalSpace G] {Z : Action G}

/-- A section of the induced representation can be chosen to have
any prescribed elementary tensor as value at the identity. -/
structure Model (u : Position C S .M z) (d : S.toClassicalGroup.CoverData)
    (F : GLUnitary.Family L) (hr : L.quaternionic = false)
    (x : L.model.U) (y : C.Unip S.rows .M z) (Z : Action G) where
  Q : Subgroup G
  K : Subgroup G
  [compact : CompactSpace K]
  [meas : MeasurableSpace K]
  [opens : OpensMeasurableSpace K]
  dk : Measure K
  [finite : IsFiniteMeasureOnCompacts dk]
  [support : dk.IsOpenPosMeasure]
  split : InducedUnitary.Decomposition Q dk
  sections : InducedUnitary.Sections split (action u d F hr x y) Z
  prescribed : ∀ (v : (GLUnitary.covered hr (F.rep x)).V) (w : (T.rep .M z y.val).V),
    ∃ t, sections.realize t 1 = pureTensor v w

attribute [instance] Model.compact Model.meas Model.opens Model.finite Model.support

namespace Model
variable (P : Model u d F hr x y Z)

theorem dense : DenseRange (fun t ↦ P.sections.realize t 1) := by
  let R := ((ContinuousMap.evalCLM ℂ (1 : G)).comp P.sections.realize).toLinearMap.range
  intro v
  change v ∈ R.topologicalClosure
  refine CompletedTensor.induct (E := (GLUnitary.covered hr (F.rep x)).V)
    (F := (T.rep .M z y.val).V) (P := fun w ↦ w ∈ R.topologicalClosure)
    v R.isClosed_topologicalClosure ?_ (fun _ _ ↦ R.topologicalClosure.add_mem)
  intro a b
  exact R.le_topologicalClosure (P.prescribed a b)

include P in
theorem normalized :
    InducedUnitary.Normalized (GLUnitary.covered hr (F.rep x)) (T.rep .M z y.val) Z :=
  P.sections.normalized_quotient P.dense

/-- If a central involution of the ambient group maps to the surviving
deck sign in the Levi, the induced representation is genuine. -/
theorem genuine (q : P.Q) (hc : ∀ g : G, Commute q.val g) (hs : q.val * q.val = 1)
    (he : P.sections.levi q = epsilon u d L.rows) (t : Z.V) : Z.act q.val t = -t := by
  have hp := P.split.positive q
  have hq : q*q = 1 := Subtype.ext hs
  have had : P.split.δ q * P.split.δ q = 1 := by rw [← map_mul,hq,map_one]
  have hd : P.split.δ q = 1 := by nlinarith
  apply P.sections.faithful
  apply ContinuousMap.ext
  intro g
  rw [P.sections.translate,(hc g).eq.symm,P.sections.covariance,he,hd,
    Real.sqrt_one,Complex.ofReal_one,one_smul,action_genuine,map_neg]
  rfl

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] (hL : A.Problem.linear L ∈ D.typeA)
  (hF : F ∈ D.linearFamilies L) (hy : Unitarizable (T.rep .M z y.val))

include P hL hF hy

theorem unitary (hs : Z.Simple) : Unitarizable Z :=
  P.normalized.unitarizable (F.covered_unitary hL hF hr x).1 hy hs

theorem of_simple_levi (hs : (action u d F hr x y).Simple) : Unitarizable Z :=
  P.sections.unitarizable (action_unitary_of_simple u d F hr x y hL hF hy hs)

end Model

end BMSZ.Theory.MetaplecticLevi
