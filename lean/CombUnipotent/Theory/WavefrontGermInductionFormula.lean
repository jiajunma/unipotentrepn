import CombUnipotent.Theory.WavefrontGermChosenKernel

/-! # The normalized induction character formula on all chosen sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open FullBound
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
  (m : GoodParabolic.Base D W b c p hd)

variable {k : Cases (L.obj p).sig.kind (p.program (L.labels p) (L.labels p.tail) hd).orbit}
  (u : m.Z.family.Coordinates k)

variable (g : HasPrefix m)
open WavefrontRow.Incidence.Germs
variable (w : TraceTests u) (μ : ProductMeasure u w)
    (j : {ψ // u.frame.native.Natural ψ})

set_option maxHeartbeats 1900000 in
theorem row_trace (tr : SmoothTraces m u g w μ j) (f : w.target.test) :
    w.target.trace (rowTarget m u g j) f =
      w.source.trace (rowSource m u g j) (w.constant u f) := by
  let : UniformSpace g.choose.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup g.choose.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace g.choose.E := g.choose_spec.series.theorem_10_9.1.complete
  have : SeparatingDual ℂ g.choose.E := Moment.separating
  obtain ⟨D,hD⟩ := tr.expansion f
  have hπ := g.choose_spec.series.theorem_10_9.1.genuine
  exact compact_formula u w μ (E := g.choose.E) g.choose.π j.val hπ j.prop
    (chosen_vector m u g j).some (sectionAt_spec m u g.choose_spec j).weak_action.orbit
    tr.target tr.source
    (weighted_continuous u w μ (E := g.choose.E) g.choose.π j.val hπ j.prop g.choose.strong) f D hD

variable (f : NativeFiltration m u g)
    (r : real_source u) (n : {ψ // u.frame.native.Natural ψ} → real_target u)
    (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))

theorem row_formula (tr : ∀ j, SmoothTraces m u g w μ j) :
    (rowCharacter m u g f r n a e w).p.Formula :=
  (w.formula_iff u (rowSource m u g) (rowTarget m u g)).mpr
    (fun j ↦ row_trace m u g w μ j (tr j))

end BMSZ.Theory.GoodIntegral
