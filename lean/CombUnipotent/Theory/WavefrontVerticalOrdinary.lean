import CombUnipotent.Theory.WavefrontVerticalWindow
import CombUnipotent.Theory.WavefrontColumnCharacterModels

/-! # Supplying regularity at each actual flag from its single-group model -/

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

variable (f : NativeFiltration m u g)
    (r : real_source u) (n : {ψ // u.frame.native.Natural ψ} → real_target u)
    (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))

theorem ordinary_of_source_character
    (hc : ∀ φ : w.source.test, HasCompactSupport φ.val)
    (hs : ∀ j, (sourceCharacter m u g w μ j).Valid)
    (h : (rowCharacter m u g f r n a e w).Expansions) :
    (rowCharacter m u g f r n a e w).Ordinary := by
  obtain ⟨D,hD⟩ := h
  obtain ⟨S,hS,hW⟩ := test_window u w (rowSource m u g) (rowTarget m u g) hc D.A D.B
  refine ⟨D.cut hW,fun j hj ↦ ?_⟩
  have ht := ((source_valid m u g w μ j).mp (hs j)).1
  let q : CharacterSpace.Parabolic (Levi u) m.U.G :=
    w.parabolic u (rowSource m u g) (rowTarget m u g)
  have hr : WavefrontRow.Incidence.Germs.Regular q.source
      (rowSource m u g j) (Function.support (D.cut hW).coords.J) :=
    regular_on_compact ht hS (D.cut_support hW)
  exact ⟨⟨hr,(hD j hj).1⟩,(hD j hj).2⟩

end BMSZ.Theory.GoodIntegral
