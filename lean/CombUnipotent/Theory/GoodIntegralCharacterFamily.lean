import CombUnipotent.Theory.GoodIntegralResidualOnce
import CombUnipotent.Theory.GoodIntegralFamilyHistory

/-! # A single flag and all its actual vector sections -/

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

/-- Only the existence of good filtrations on these actions. -/
def NativeFiltration : Prop :=
  ∀ j : {ψ // u.frame.native.Natural ψ}, ∃ M,
    Moment.Layers.Good (m.U.native.paths (m.Z.phase (picked (p.program (L.labels p)
      (L.labels p.tail) hd))).target.finite) m.U.native.K.subtype (ChosenAction m u g j).τ M

variable (f : NativeFiltration m u g)
    (r : real_source u) (n : {ψ // u.frame.native.Natural ψ} → real_target u)

/-- The smooth action, its filtration and its compact test are fixed
before either character comparison is invoked. -/
def characterFamily : InducedFamily m.Z u {ψ // u.frame.native.Natural ψ} where
  Y := ChosenAction m u g
  M j := (f j).choose
  good j := (f j).choose_spec
  m := r
  n := n

theorem character_vector (j : {ψ // u.frame.native.Natural ψ}) :
    Nonempty (VectorSection u j.val g.choose.π ((characterFamily m u g f r n).Y j)) :=
  chosen_vector m u g j

variable (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))

def characterProblem :=
  (characterFamily m u g f r n).parabolic m.Z u (prior_reading (k := k) m a g.choose_spec e)

theorem CharacterInputs.of_problem
    (l : ∀ g : HasPrefix m, ∃ (f : NativeFiltration m u g) (r : real_source u)
      (n : {ψ // u.frame.native.Natural ψ} → real_target u),
      let J := characterProblem m u g f r n a e
      J.SchmidVilonen ∧ WavefrontEquation J) :
    CharacterInputs m u a e := by
  intro g
  obtain ⟨f,r,n,sv,eq⟩ := l g
  exact ⟨g.choose,g.choose_spec,_,characterFamily m u g f r n,sv,eq,
    fun ψ hψ ↦ ⟨⟨ψ,hψ⟩,character_vector m u g f r n ⟨ψ,hψ⟩⟩⟩

end BMSZ.Theory.GoodIntegral
