import CombUnipotent.Theory.WavefrontGermRow

/-! # Normalization and fullness of the registered models -/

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

open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing

variable (j : {ψ // u.frame.native.Natural ψ})

set_option maxHeartbeats 1800000 in
/-- No representation chosen by a wavefront formula. The very same
section evaluations implement translation and normalized induction. -/
theorem row_full :
    ∃ V : VectorSection u j.val g.choose.π (ChosenAction m u g j),
      (∀ (z y : m.U.G) (v : (ChosenAction m u g j).X),
        V.ev y ((rowTarget m u g j).act z v) = V.ev (y*z) v) ∧
      ∀ φ : m.U.G → g.choose.E,
        (∃! v : (ChosenAction m u g j).X, ∀ y, V.ev y v = φ y) ↔
        (∀ (l : g.choose.E →L[ℂ] ℂ) n,
          Extension.order {d | Direction d} (fun y ↦ l (φ y)) n) ∧
        ∀ (l : Levi u) (n : u.frame.native.par.N) y,
          φ (l.val * n.val * y) =
            (Real.sqrt (delta u l) : ℂ) • (rowSource m u g j).act l (φ y) := by
  let : UniformSpace g.choose.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup g.choose.E := isUniformAddGroup_of_addCommGroup
  obtain ⟨V⟩ := chosen_vector m u g j
  exact ⟨V,V.right,realization u (E := g.choose.E) g.choose.π j.val
    g.choose_spec.series.theorem_10_9.1.genuine j.prop V⟩

end BMSZ.Theory.GoodIntegral
