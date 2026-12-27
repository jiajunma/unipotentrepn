import CombUnipotent.Theory.DistributionLinear

/-! # Conjugation of traces derived from character independence and finite length -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Langlands (pull)
open UnitaryLift (ShortExact)

namespace CharacterSpace
variable {D : LocalData} [LocalAssumptions D] {G H : Type} [Group G] [Group H]
    {X : CharacterSpace G} {I : Type}
variable (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects)

def category (X : CharacterSpace G) : GoodCoinvariant.Category :=
  { G := G, cw := X.cw }

def transport (f : G →* G) (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects) :
    (X.test →ₗ[ℂ] ℂ) →ₗ[ℂ] (X.test →ₗ[ℂ] ℂ) :=
  linearize (fun i ↦ X.trace (pull f i.property.choose)) hx hc

def matchPull (f : G →* G) {U V : Action G} (e : Action.Match U V) :
    Action.Match (pull f U) (pull f V) :=
  ⟨e.f,fun g ↦ e.intertwines (f g),e.top,e.onto⟩

theorem simplePull (f : G →* G) (hf : Function.Surjective f) {U : Action G} (su : U.Simple) :
    (pull f U).Simple := by
  refine ⟨su.1,fun W hw k ↦ su.2 W hw ?_⟩
  intro g
  obtain ⟨a,rfl⟩ := hf g
  exact k a

variable (f : G →* G) (stable : ∀ U ∈ X.cw, pull f U ∈ X.cw)
include stable

theorem transport_simple {U : Action G} (hu : U ∈ X.cw) (su : U.Simple) :
    transport f hx hc (X.trace U) = X.trace (pull f U) := by
  unfold transport
  rw [linearize_simple hx hc _ hu su]
  let i : X.Spectrum := ⟨X.trace U,U,hu,su,rfl⟩
  obtain ⟨hv,sv,h⟩ := i.property.choose_spec
  apply trace_match hx hc (stable _ hv) (stable _ hu)
  exact matchPull f (simple_match hx hv hu sv su h).some

theorem transport_finite {U : Action X.category.G} (hu : U ∈ X.cw)
    (len : GoodCoinvariant.Length X.category U) :
    transport f hx hc (X.trace U) = X.trace (pull f U) := by
  have A := LocalAssumptions.characterAdditive X hx
  induction len with
  | zero h =>
    rw [A.1 _ hu h,A.1 _ (stable _ hu) h,map_zero]
  | step ha hb hy e s _ ih =>
    rw [A.2 _ ha _ hb _ hy e,map_add,ih ha,transport_simple hx hc f stable hy s]
    exact (A.2 _ (stable _ ha) _ (stable _ hb) _ (stable _ hy) (pullExact f e)).symm

theorem transport_trace (r : X.category ∈ D.smoothCategories)
    {U : Action G} (hu : U ∈ X.cw) :
    transport f hx hc (X.trace U) = X.trace (pull f U) :=
  transport_finite hx hc f stable hu (LocalAssumptions.smoothFinite _ r U hu)

end CharacterSpace

end BMSZ.Theory
