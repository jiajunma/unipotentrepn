import CombUnipotent.Theory.WavefrontColumnBaire

/-! # Admissibility of the chosen section action before the character comparison -/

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
open WavefrontRow.Incidence.Germs.Column

theorem row_admissible (r : NativeFiltration m u g) :
    Column.Admissible m.U.native.K (rowTarget m u g j) := by
  intro S hS
  let Y := ChosenAction m u g j
  obtain ⟨M,hM⟩ := r j
  have hc : @CompleteSpace Y.X (IsTopologicalAddGroup.rightUniformSpace _) := by
    rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  have : SeparatingDual ℂ Y.X := Moment.separating
  exact coefficients Y.τ hc hM.countableTypes S

theorem filtered_bifinite (r : NativeFiltration m u g)
    (ts : FiniteRule μ.dl w.source (rowSource m u g j))
    (tr : FiniteRule m.U.dg w.target (rowTarget m u g j))
    (f : w.target.test) (hl : LeftSmooth f.val) (hb : Bifinite m.U.native.K f.val) :
    w.target.trace (rowTarget m u g j) f =
      w.source.trace (rowSource m u g j) (w.constant u f) :=
  row_bifinite m u g w μ j (row_admissible m u g j r) ts tr f hl hb

end BMSZ.Theory.GoodIntegral
