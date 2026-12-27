import CombUnipotent.Theory.DistributionCases

/-! # Closed graph and open mapping for changes of the smooth induction model -/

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

/-- The two topological properties needed for passage between models.
The uniformity is the one determined by the additive group. -/
structure CompleteModel (X : Action G) : Prop where
  count : FirstCountableTopology X.V
  complete : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)

theorem regular {s : Kind} {z : Signs} {S : Stage} {T : Tower} {C : Charts T}
    {u : Position C S s z} {a : T.A} (h : u.Regular a) : CompleteModel (T.rep s z a) :=
  ⟨h.count,h.complete⟩

namespace CompleteModel
variable {X : Action G} {Y : Action H}

theorem baire (h : CompleteModel X) : BaireSpace X.V := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let := h.count
  let := h.complete
  exact frechet_baire _

theorem graph (a : CompleteModel X) (b : CompleteModel Y) (T : X.V →ₗ[ℂ] Y.V)
    (closed : ∀ x y (u : ℕ → X.V), Tendsto u atTop (𝓝 x) →
      Tendsto (fun n ↦ T (u n)) atTop (𝓝 y) → T x = y) : Continuous T := by
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  let := a.count
  let := a.baire
  let := b.count
  let := b.complete
  exact continuous_of_graph T closed

theorem openMap (a : CompleteModel X) (b : CompleteModel Y) (T : X.V →L[ℂ] Y.V)
    (onto : Function.Surjective T) : IsOpenMap T := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let := a.count
  let := a.complete
  let := b.count
  let := b.baire
  exact open_of_surjective T onto

end CompleteModel
end SmoothInduction

end BMSZ.Theory
