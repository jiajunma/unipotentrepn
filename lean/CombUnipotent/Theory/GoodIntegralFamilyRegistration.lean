import CombUnipotent.Theory.GoodIntegralFixedInduced
import CombUnipotent.Theory.WavefrontFamilyLocal

/-! # A single selected family supplies all the required target comparisons -/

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

/-- It is enough to register a family of Levi extensions containing
the normalized section model at each required natural character. Only
the selected indices need a matrix support calculation. -/
def RegisteredFamily : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X)
      (ι : Type) (d : InducedFamily m.Z u ι),
      d.parabolic m.Z u (prior_reading (k := k) m a hx e) ∈ D.parabolics ∧
      ∀ ψ, u.frame.native.Natural ψ → ∃ j, Nonempty (VectorSection u ψ X.π (d.Y j)) ∧
        MatrixSupport m.Z u (d.Y j).τ

theorem InducedInputs.of_family [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (t : RegisteredFamily m u a e) :
    InducedInputs m u := by
  intro h
  obtain ⟨X,hx,ι,d,r,f⟩ := t h
  refine ⟨X,hx,fun ψ hψ ↦ ?_⟩
  obtain ⟨j,hj,hb⟩ := f ψ hψ
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  exact ⟨d.Y j,hj,d.registered m.Z u (prior_reading (k := k) m a hx e) j Q.member Q.setup r hb⟩

/-- The normalization and geometric tests can be given directly on the
small sections. This construction only uses the preceding series. -/
theorem RegisteredFamily.of_sections
    (t : (∃ X, Prefix W C L p.tail X) →
      ∃ (X : Smooth (L.obj p.tail)) (hx : Prefix W C L p.tail X)
        (ι : Type) (d : InducedFamily m.Z u ι),
        d.parabolic m.Z u (prior_reading (k := k) m a hx e) ∈ D.parabolics ∧
        ∀ ψ, u.frame.native.Natural ψ → ∃ j, SmallSections m.Z X u ψ (d.Y j) ∧
          MatrixSupport m.Z u (d.Y j).τ) :
    RegisteredFamily m u a e := by
  intro h
  obtain ⟨X,hx,ι,d,r,f⟩ := t h
  refine ⟨X,hx,ι,d,r,fun ψ hψ ↦ ?_⟩
  obtain ⟨j,hj,hb⟩ := f ψ hψ
  let N := Directional.normalized u ψ hψ.continuous
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have z : Analytic m.Z X u ψ N.1 (d.Y j) := hj.geometry hψ N.2 _ ()
  exact ⟨j,z.vector Q.setup Q.member hx.series.theorem_10_9.1 (GoodGrowth.series hx.series) hψ,hb⟩

end BMSZ.Theory.GoodIntegral
