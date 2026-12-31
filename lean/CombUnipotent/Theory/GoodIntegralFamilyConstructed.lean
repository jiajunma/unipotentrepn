import CombUnipotent.Theory.GoodIntegralFamilyRegistration

/-! # The parabolic comparison on the actual open-cell quotients -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Directional WavefrontRow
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

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

variable (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))

/-- The selected family consists of exactly the natural characters. -/
def sectionAt {X : Smooth (L.obj p.tail)} (hx : Prefix W C L p.tail X)
    (j : {ψ // u.frame.native.Natural ψ}) : ClassicalGroup.Sections m.U :=
  (open_cells m u X hx.series j.val j.prop).choose

theorem sectionAt_spec {X : Smooth (L.obj p.tail)} (hx : Prefix W C L p.tail X)
    (j : {ψ // u.frame.native.Natural ψ}) :
    SmallSections m.Z X u j.val (sectionAt m u hx j) :=
  (open_cells m u X hx.series j.val j.prop).choose_spec

/-- The character cycles in the registration are free variables.
All graded classes and bounded loci use the actual sections. -/
def ConstructedFamily : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X)
      (hb : ∀ j, MatrixSupport m.Z u (sectionAt m u hx j).τ) (r : real_source u)
      (n : {ψ // u.frame.native.Natural ψ} → real_target u),
      let d := InducedFamily.of_matrix m.Z u (sectionAt m u hx) hb r n
      d.parabolic m.Z u (prior_reading (k := k) m a hx e) ∈ D.parabolics

theorem ConstructedFamily.registered (t : ConstructedFamily m u a e) :
    RegisteredFamily m u a e := by
  apply RegisteredFamily.of_sections
  intro h
  obtain ⟨X,hx,hb,r,n,g⟩ := t h
  let d := InducedFamily.of_matrix m.Z u (sectionAt m u hx) hb r n
  exact ⟨X,hx,_,d,g,fun ψ hψ ↦ ⟨⟨ψ,hψ⟩,sectionAt_spec m u hx ⟨ψ,hψ⟩,hb ⟨ψ,hψ⟩⟩⟩

theorem InducedInputs.of_constructed_family [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
    (t : ConstructedFamily m u a e) : InducedInputs m u :=
  of_family m u a e (t.registered m u a e)

end BMSZ.Theory.GoodIntegral
