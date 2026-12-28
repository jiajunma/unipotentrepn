import CombUnipotent.Theory.WavefrontOriginSection

/-! # Registration once per Siegel character for small sources -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open GoodIntegral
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

variable (h : (L.obj p.tail).sig.dim ≤ 1)

/-- The first action is fixed on the scalar field, with the true
metaplectic sign when the defining space has rank zero. -/
def OriginPairs : Prop :=
  let S := origin (m.Z.phase P.k).source h
  ∀ j, ∃ (Y : ClassicalGroup.Sections m.U) (a : Pair m.Z P.chart S.τ Y.τ),
    model m.Z P.chart a ∈ D.parabolics ∧ Nonempty (VectorSection P.chart (P.ψ j) S.τ Y)

theorem OriginPairs.signed (r : OriginPairs m P h) : SignedRepresentatives m P := by
  intro X hX j
  obtain ⟨Y,a,ha,hv⟩ := r j
  obtain ⟨e,he⟩ := origin_series (m.Z.phase P.k).source h hX
  exact ⟨origin (m.Z.phase P.k).source h,Y,a,.registered ha,hv,originSign _,e,he⟩

theorem OriginPairs.realizations (r : OriginPairs m P h) (a : AnalyticRows m P) :
    Realizations m P :=
  (r.signed m P h).realizations m P a

include h in
theorem realizations_of_origin {X₀ : Smooth (L.obj p.tail)} (h₀ : Series p.tail X₀)
    (r : ∀ j, RepresentativeSign m.Z P.chart D X₀ (P.ψ j)) (a : AnalyticRows m P) :
    Realizations m P := by
  refine SignedRepresentatives.realizations m P ?_ a
  intro X hX j
  obtain ⟨S,Y,v,hv,w,δ,f,hf⟩ := r j
  obtain ⟨e,he⟩ := same_origin (m.Z.phase P.k).source h h₀ hX
  refine ⟨S,Y,v,hv,w,δ,f.trans e,fun g x ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply,hf,map_smul,he]
  rfl

end BMSZ.Theory.WavefrontRow
