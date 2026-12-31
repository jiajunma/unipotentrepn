import CombUnipotent.Theory.WavefrontChainSections

/-! # The principal comparison needs only the actual inducing representation -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  (m : GoodParabolic.Base D W b c p hd) (P : m.Z.family.SiegelFactors)

variable {X Y : Smooth (L.obj p.tail)}

variable [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))

include e hv hc

theorem ChartsAt.principal (g : ChartsAt m P X) (q : Agreement m P X) (hx : Series p.tail X) :
    PrincipalAt (L.labels p) (L.labels p.tail) hd m.Z.family X := by
  have he := GoodDirections.exponentials _ a hv
  have h := P.parabolic m.Z (m.rallis P)
    (g.geometries m P q hx).charts
  exact parabolic_principal _ _ _ m.Z a e hx.theorem_10_9.1 he
    (GoodGrowth.sobolev hx he hc) (GoodGrowth.series hx) h

theorem ChartsAt.principal_data (g : ChartsAt m P X) (q : Agreement m P X)
    (hx : Series p.tail X) :
    ∃ w : Witness X, m.Z.family.PrincipalData X.π w.pair (L.obj p.tail).cycle :=
  g.principal m P a e hv hc q hx
    (FamilyBounds.margins _ _ _ m.Z.family (L.predecessor p.tail)).2

end BMSZ.Theory.WavefrontRow
