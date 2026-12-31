import CombUnipotent.Theory.GoodIntegralFamilyFrames
import CombUnipotent.Theory.WavefrontFamilyTransport

/-! # Independent sources for the local character and support theorems -/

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

/-- A single registered family of Levi extensions covering the natural
characters. The separate matrix estimate may use other realizations. -/
def LeviSources : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X)
      (ι : Type) (d : InducedFamily m.Z u ι),
      d.parabolic m.Z u (prior_reading (k := k) m a hx e) ∈ D.parabolics ∧
      ∀ ψ, u.frame.native.Natural ψ → ∃ j, Nonempty (VectorSection u ψ X.π (d.Y j))

/-- The support frame for each character may live on a different
predecessor of the fixed tower. -/
def SupportSources : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∀ ψ, u.frame.native.Natural ψ → ∃ X, Prefix W C L p.tail X ∧
      ∃ Y, Nonempty (VectorSection u ψ X.π Y) ∧
        FrameOn D u.split.flag
          (momentDescent (p.program (L.labels p) (L.labels p.tail) hd).orbit
            ((L.obj p.tail).signs.1+(L.obj p.tail).signs.2)) Y

theorem FamilyFrames.of_sources (z : Covers L) (l : LeviSources m u a e)
    (s : SupportSources m u) : FamilyFrames m u a e := by
  intro h
  obtain ⟨X,hx,ι,d,r,f⟩ := l h
  refine ⟨X,hx,ι,d,r,fun ψ hψ ↦ ?_⟩
  obtain ⟨j,⟨v⟩⟩ := f ψ hψ
  obtain ⟨X',hx',Y,⟨w⟩,g⟩ := s h ψ hψ
  obtain ⟨q,hq⟩ := Prefix.unique b z hx' hx
  exact ⟨j,⟨v⟩,g.identify w v q hq⟩

theorem InducedInputs.of_sources [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
    [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (z : Covers L)
    (l : LeviSources m u a e) (s : SupportSources m u) : InducedInputs m u :=
  of_family_frames m u a e (FamilyFrames.of_sources m u a e z l s)

end BMSZ.Theory.GoodIntegral
