import CombUnipotent.Howe.VacuumPreimage

/-!
# The target vacuum character is exhausted by evaluation

The target can be reducible. It suffices that all the joint values
span a dense subspace. The finite rank on the source guarantees
closedness of the image at the vacuum.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic Heisenberg
open BMSZ.Analysis.SectionTen.Moment VacuumCriterion
attribute [local instance] dk_compact dk_count dk_open dk_finite dk_right dk_left

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}

variable {X : Action A.G} {Y : Action S.G} (b : P.smoothPair.Joint X Y)
  (hx : CasselmanWallach P.source (operators X)) (hy : SmoothModerate S (operators Y))

include hx in
theorem vacuum_finite :
    FiniteDimensional ℂ (LinearMap.range (b.atVector (Vacuum.vector P.dim))) := by
  obtain ⟨C,hc,he⟩ := P.vacuum_column
  obtain ⟨t,hf,ht⟩ := hc.smooth.1 X hx
  rw [← he]
  exact b.finite_column (C := smoothColumn C) hf (b.transfer_source ht)

include hx hy in
theorem vacuum_surjective
    (hd : ∀ U : Submodule ℂ Y.V, IsClosed (U : Set Y.V) → (∀ x w, b.B x w ∈ U) → U = ⊤)
    (y : Y.V) (h : y ∈ P.vacuumTarget (operators Y)) :
    ∃ x ∈ P.vacuumSource (operators X), b.B x (Vacuum.vector P.dim) = y := by
  have := hy.poly
  have := hy.count
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hy.complete
  obtain ⟨p,_,ha,ht,_⟩ := average S.dk (r := (operators Y).comp S.native.K.subtype)
    P.continuous_targetCharacter (fun y ↦ (hy.strong y).comp continuous_subtypeVal)
  let R : Submodule ℂ Y.V := LinearMap.range (b.atVector (Vacuum.vector P.dim))
  have : FiniteDimensional ℂ R := vacuum_finite b hx
  have hc : IsClosed (R : Set Y.V) := R.isClosed_of_finiteDimensional
  let Q := R.comap p.toLinearMap
  have hq : IsClosed (Q : Set Y.V) := hc.preimage p.continuous
  let B : X.V →ₗ[ℂ] Model P.dim →ₗ[ℂ] Y.V := b.B
  let D : Submodule ℂ (Model P.dim) := ⨅ x : X.V, Q.comap (B x)
  have hm (w : Model P.dim) : w ∈ D ↔ ∀ x, B x w ∈ Q :=
    Submodule.mem_iInf (fun x ↦ Q.comap (B x))
  have hc' : IsClosed (D : Set (Model P.dim)) := by
    have he : (D : Set (Model P.dim)) = ⋂ x, B x ⁻¹' (Q : Set Y.V) := by
      ext w
      rw [Set.mem_iInter]
      exact hm w
    rw [he]
    exact isClosed_iInter fun x ↦ hq.preimage (b.continuous_right x)
  have hD : D = ⊤ := by
    apply P.vacuum_spans.2 D hc'
    · refine (hm _).mpr fun x ↦ ?_
      change p (B x (Vacuum.vector P.dim)) ∈ R
      rw [ht (B x (Vacuum.vector P.dim)) (vacuum_image b x)]
      exact LinearMap.mem_range_self _ x
    · intro k w
      refine (hm _).mpr fun x ↦ ?_
      have he : B x (P.compactTarget k w) =
          ((operators Y).comp S.native.K.subtype) k (B x w) := b.target_act k.val x w
      change p (B x (P.compactTarget k w - P.targetCharacter k • w)) ∈ R
      rw [map_sub,map_smul,he,map_sub,map_smul,ha,sub_self]
      exact R.zero_mem
    intro a w hw
    refine (hm _).mpr fun x ↦ ?_
    have he : B x (P.sourceOperators a w) = B (X.act a⁻¹ x) w := b.source_act a x w
    rw [he]
    exact (hm _).mp hw _
  have hQ := hd Q hq fun x w ↦ (hm _).mp (hD.symm ▸ Submodule.mem_top) x
  have hy' : y ∈ Q := hQ.symm ▸ Submodule.mem_top
  have hr : p y ∈ R := hy'
  rw [ht y h] at hr
  obtain ⟨x,hx'⟩ := hr
  obtain ⟨z,hz,he⟩ := vacuum_preimage b hx hy x
  exact ⟨z,hz,he.trans hx'⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
