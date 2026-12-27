import CombUnipotent.Theory.SectionJet

/-! # Continuous linear lifting to the full space of normalized smooth sections -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]

variable [TopologicalSpace G] {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action H} {Y : Action G} {S : Sections A X Y}
    {Z : Set (ℝ → G)}

def Covariant (S : Sections A X Y) (f : G → X.V) : Prop :=
  ∀ (q : Q) (a : G), f (q*a) = (Real.sqrt (A.δ q) : ℂ) • X.act (S.levi q) (f a)

/-- A realization by all normalized smooth sections. Prescribing
values at the identity alone does not give the lifting property. -/
structure Full (S : Sections A X Y) (Z : Set (ℝ → G)) : Prop where
  complete : CompleteModel Y
  smooth : ∀ y, Smooth Z (S.realize y)
  onto : ∀ f : G → X.V, Smooth Z f → Covariant S f → ∃ y, ∀ a, S.realize y a = f a

def value (S : Sections A X Y) (g : G) : Y.V →L[ℂ] X.V :=
  (ContinuousMap.evalCLM ℂ g).comp S.realize

theorem same (S : Sections A X Y) {x y : Y.V} (h : ∀ a, S.realize x a = S.realize y a) :
    x = y := S.faithful (ContinuousMap.ext h)

namespace Full
variable {V : Action M}

/-- Continuous linearity follows from the pointwise formula, without
assuming any continuity of a chosen inverse to realization. -/
theorem linear (m : CompleteModel Y) (c : CompleteModel V) (L : G → V.V →L[ℂ] X.V)
    (h : ∀ v, ∃ y, ∀ a, S.realize y a = L a v) :
    ∃ T : V.V →L[ℂ] Y.V, ∀ v a, S.realize (T v) a = L a v := by
  choose T hT using h
  let B : V.V →ₗ[ℂ] Y.V := {
    toFun := T
    map_add' v w := same S (fun a ↦ by rw [map_add,add_apply,hT,hT,hT,map_add])
    map_smul' k v := same S (fun a ↦ by
      rw [map_smul,smul_apply,hT,hT,map_smul,RingHom.id_apply]) }
  have h : Continuous B := by
    apply c.graph m
    intro x y u hu hv
    apply same S
    intro a
    have hL := ((value S a).continuous.tendsto y).comp hv
    have hr := ((L a).continuous.tendsto x).comp hu
    change Tendsto (fun n ↦ S.realize (T (u n)) a) atTop (𝓝 (S.realize y a)) at hL
    simp only [hT] at hL
    exact (hT x a).trans (tendsto_nhds_unique hr hL)
  exact ⟨⟨B,h⟩,hT⟩

theorem lift (m : Full S Z) (c : CompleteModel V) (L : G → V.V →L[ℂ] X.V)
    (sm : ∀ v, Smooth Z (fun a ↦ L a v)) (co : ∀ v, Covariant S (fun a ↦ L a v)) :
    ∃ T : V.V →L[ℂ] Y.V, ∀ v a, S.realize (T v) a = L a v :=
  linear m.complete c L (fun v ↦ m.onto _ (sm v) (co v))

end Full

omit [TopologicalSpace G] in
theorem matched {V : Action G} (c : CompleteModel V) (b : CompleteModel Y)
    (T : V.V →L[ℂ] Y.V) (hi : V.Intertwines Y T) (hf : Function.Injective T)
    (ho : Function.Surjective T) : Nonempty (Action.Match V Y) :=
  ⟨T,hi,(IsOpenEmbedding.of_continuous_injective_isOpenMap T.continuous hf
    (c.openMap b T ho)).toIsEmbedding,ho⟩

end SmoothInduction

end BMSZ.Theory
