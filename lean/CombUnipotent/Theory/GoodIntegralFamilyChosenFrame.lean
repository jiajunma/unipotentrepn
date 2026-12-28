import CombUnipotent.Theory.GoodIntegralFamilyHistory
import CombUnipotent.Theory.WavefrontFamilySelector

/-! # Recovering a support frame for the chosen prefix -/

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

/-- Identify the predecessor and then its actual sections before
selecting a support frame. The selected frame stays in the original list. -/
theorem SupportSources.frame_at (z : Covers L) (s : SupportSources m u)
    (g : HasPrefix m) (j : {ψ // u.frame.native.Natural ψ}) :
    FrameOn D u.split.flag
      (momentDescent (p.program (L.labels p) (L.labels p.tail) hd).orbit
        ((L.obj p.tail).signs.1+(L.obj p.tail).signs.2)) (ChosenAction m u g j) := by
  obtain ⟨X,hx,Y,⟨w⟩,r⟩ := s g j.val j.prop
  obtain ⟨v⟩ := chosen_vector m u g j
  obtain ⟨q,hq⟩ := Prefix.unique b z hx g.choose_spec
  exact r.identify w v q hq

theorem SupportSources.on_chosen (s : ∀ (g : HasPrefix m) (j : {ψ // u.frame.native.Natural ψ}),
    FrameOn D u.split.flag
      (momentDescent (p.program (L.labels p) (L.labels p.tail) hd).orbit
        ((L.obj p.tail).signs.1+(L.obj p.tail).signs.2)) (ChosenAction m u g j)) :
    SupportSources m u := by
  intro g ψ hψ
  let j := (⟨ψ,hψ⟩ : {ψ // u.frame.native.Natural ψ})
  exact ⟨g.choose,g.choose_spec,_,chosen_vector m u g j,s g j⟩

end BMSZ.Theory.GoodIntegral
