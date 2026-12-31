import CombUnipotent.Theory.GoodIntegralFamilyConstructed
import CombUnipotent.Theory.WavefrontFamilyFrame

/-! # Local classical inputs on the selected family and support frames -/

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

/-- For each natural character choose an index of the registered
family and a support frame for its actual quotient action. -/
def FamilyFrames : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X)
      (ι : Type) (d : InducedFamily m.Z u ι),
      d.parabolic m.Z u (prior_reading (k := k) m a hx e) ∈ D.parabolics ∧
      ∀ ψ, u.frame.native.Natural ψ → ∃ j, Nonempty (VectorSection u ψ X.π (d.Y j)) ∧
        FrameOn D u.split.flag
          (momentDescent (p.program (L.labels p) (L.labels p.tail) hd).orbit
            ((L.obj p.tail).signs.1+(L.obj p.tail).signs.2)) (d.Y j)

variable [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

omit hSchmidVilonen hWavefrontInduction in
theorem FamilyFrames.registered (t : FamilyFrames m u a e) :
    RegisteredFamily m u a e := by
  intro h
  obtain ⟨X,hx,ι,d,r,f⟩ := t h
  refine ⟨X,hx,ι,d,r,fun ψ hψ ↦ ?_⟩
  obtain ⟨j,v,b⟩ := f ψ hψ
  exact ⟨j,v,b.matrix m.Z u⟩

theorem InducedInputs.of_family_frames (t : FamilyFrames m u a e) :
    InducedInputs m u :=
  of_family m u a e (t.registered m u a e)

end BMSZ.Theory.GoodIntegral
