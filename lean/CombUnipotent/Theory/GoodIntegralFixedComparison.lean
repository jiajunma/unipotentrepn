import CombUnipotent.Theory.GoodIntegralFixedCatalog
import CombUnipotent.Theory.WavefrontHistoryInduced

/-! # The wavefront inputs on actual normalized sections -/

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

/-- One smooth vector realization per character. The analytic charts
used by the integral are supplied independently by the slice theorem. -/
def InducedInputs : Prop :=
  (∃ X, Prefix W C L p.tail X) →
    ∃ X, Prefix W C L p.tail X ∧
      ∀ ψ, u.frame.native.Natural ψ → ∃ Y,
        Nonempty (VectorSection u ψ X.π Y) ∧ TargetInputs m.Z u (L.obj p.tail).cycle Y.τ

/-- The comparison may be checked directly on one of the small
section models on this prefix. -/
theorem InducedInputs.of_sections
    (t : (∃ X, Prefix W C L p.tail X) →
      ∃ X, Prefix W C L p.tail X ∧ ∀ ψ, u.frame.native.Natural ψ → ∃ Y,
        SmallSections m.Z X u ψ Y ∧ TargetInputs m.Z u (L.obj p.tail).cycle Y.τ) :
    InducedInputs m u := by
  intro hx
  obtain ⟨X,h,f⟩ := t hx
  refine ⟨X,h,fun ψ hψ ↦ ?_⟩
  obtain ⟨Y,hy,hY⟩ := f ψ hψ
  let N := Directional.normalized u ψ hψ.continuous
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  have z : Analytic m.Z X u ψ N.1 Y := hy.geometry hψ N.2 _ ()
  exact ⟨Y,z.vector Q.setup Q.member h.series.theorem_10_9.1 (GoodGrowth.series h.series) hψ,hY⟩

theorem InducedInputs.on_constructed
    (t : (∃ X, Prefix W C L p.tail X) →
      ∃ (X : Smooth (L.obj p.tail)) (h : Prefix W C L p.tail X),
        ∀ ψ (hψ : u.frame.native.Natural ψ), TargetInputs m.Z u (L.obj p.tail).cycle
          (open_cells m u X h.series ψ hψ).choose.τ) :
    InducedInputs m u := by
  apply of_sections
  intro hx
  obtain ⟨X,h,f⟩ := t hx
  exact ⟨X,h,fun ψ hψ ↦ ⟨_,(open_cells m u X h.series ψ hψ).choose_spec,f ψ hψ⟩⟩

theorem InducedInputs.once (a : (L.obj p.tail).toClassicalGroup.CoverData)
    (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
    (t : InducedInputs m u) : Once m (nativeFactors m u) := by
  intro hx
  obtain ⟨X,h,f⟩ := t hx
  refine ⟨X,h,fun j ↦ ?_⟩
  let Q := p.program (L.labels p) (L.labels p.tail) hd
  let P := nativeFactors m u
  obtain ⟨Y,⟨w⟩,hy⟩ := f _ (P.natural j)
  exact hy.signed m.Z u (prior_reading (k := k) m a h e) Q.setup Q.member
    D h.series.theorem_10_9.1 w

end BMSZ.Theory.GoodIntegral
