import CombUnipotent.Theory.CentralBranches

/-! # Continuous enveloping algebra action on the Fréchet representative -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.QuotientDual Filter Topology

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a : T.A}

namespace Position.Regular
variable (q : u.Regular a)

/-- Weak continuity and completeness give continuity on the original space. -/
theorem continuous (r : S.R) : Continuous (q.d r) := by
  let : UniformSpace (T.rep s z a).V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup (T.rep s z a).V := isUniformAddGroup_of_addCommGroup
  have := q.complete
  have := q.poly
  have := q.count
  have := Analysis.OpenCell.frechet_baire (T.rep s z a).V
  have : SeparatingDual ℂ (T.rep s z a).V := Analysis.SectionTen.Moment.separating
  apply continuous_of_graph
  intro x y f hx hy
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  exact tendsto_nhds_unique (((q.derived.derived.weak r L).tendsto _).comp hx)
    ((L.continuous.tendsto _).comp hy)

end Position.Regular

end BMSZ.Theory
