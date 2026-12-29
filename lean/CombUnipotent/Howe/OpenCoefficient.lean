import CombUnipotent.Howe.JointQuotient
import CombUnipotent.Howe.Quotients
import CombUnipotent.Howe.RankOneImage

/-!
# A fixed coefficient of the full quotient

For a simple input, one nonzero vector suffices to present the whole
target of a surjective joint map as an open quotient of the oscillator.
The target is allowed to be reducible or zero.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair.OpenJoint
open BMSZ.Howe InducedUnitary

variable {P : Pair} {U : Action P.source.G} {Y : Action P.target.G}
  (b : P.OpenJoint U Y)

theorem dense_values (D : Submodule ℂ Y.V) (hc : IsClosed (D : Set Y.V))
    (h : ∀ u w, b.restrict.B u w ∈ D) : D = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨v,rfl⟩ := b.onto y
  refine Analysis.CompletedTensor.induct (P := fun z ↦ b.map z ∈ D) v
    (hc.preimage b.map.continuous) h ?_
  intro x y hx hy
  rw [map_add]
  exact D.add_mem hx hy

theorem single_value (su : U.Simple) {u : U.V} (hu : u ≠ 0)
    (D : Submodule ℂ Y.V) (hc : IsClosed (D : Set Y.V))
    (h : ∀ w, b.restrict.B u w ∈ D) : D = ⊤ := by
  apply b.dense_values D hc
  intro v w
  let K := D.comap (b.restrict.B.flip w)
  have ht : orbit (operators U) u ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change b.restrict.B (U.act g u) w ∈ D
    rw [← inv_inv g,← b.restrict.source_act]
    exact h _
  have hk := (orbit (operators U) u).topologicalClosure_minimal ht
    (hc.preimage (b.restrict.continuous_left w))
  rw [simple_orbit (operators U) su.2 hu] at hk
  exact hk (show v ∈ (⊤ : Submodule ℂ U.V) from Submodule.mem_top)

end BMSZ.Theory.GoodCoinvariant.Pair.OpenJoint

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

attribute [local instance] Two.model_poly

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {U : Action A.G} {Y : Action S.G} (b : P.howePair.OpenJoint U Y)

theorem open_coefficient (su : U.Simple) (hy : CasselmanWallach P.target (operators Y))
    {u : U.V} (hu : u ≠ 0) :
    ∃ q : Model P.dim →L[ℂ] Y.V, (∀ w, q w = b.restrict.B u w) ∧
      Function.Surjective q ∧ IsOpenMap q := by
  have := hy.count
  have := hy.poly
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hy.complete
  have := OpenCell.frechet_baire Y.V
  let q : Model P.dim →L[ℂ] Y.V := ⟨b.restrict.B u,b.restrict.continuous_right u⟩
  have hq (g z) : q (P.targetOperators g z) = operators Y g (q z) :=
    b.restrict.target_act g u z
  have hc := closed_image P.target P.target_moderate hy q hq
  have he := b.single_value su hu (LinearMap.range q.toLinearMap) hc
    (fun w ↦ LinearMap.mem_range_self _ w)
  have hs : Function.Surjective q := LinearMap.range_eq_top.mp he
  exact ⟨q,fun _ ↦ rfl,hs,OpenCell.open_of_surjective q hs⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
