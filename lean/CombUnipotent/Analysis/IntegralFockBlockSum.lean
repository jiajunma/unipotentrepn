import CombUnipotent.Analysis.IntegralFockBlockInclude

/-! # A pair of commuting inclusions from signatures alone -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots OrthogonalSum

variable {A U R : ClassicalGroup} (h : ActualExtension.Ambient A.sig U.sig R.sig)
  (a : A.CoverData) (u : U.CoverData) (r : R.CoverData)

include h

theorem mp : (R.sig.kind = .M ↔ A.sig.kind = .M) ∧
    (R.sig.kind = .M ↔ U.sig.kind = .M) := by
  rcases h.kinds with ⟨hr,ha,hu⟩ | ⟨ha,hu⟩
  · rcases hr with hr|hr <;> rcases ha with ha|ha <;> rcases hu with hu|hu <;>
      simp [hr,ha,hu]
  exact ⟨by rw [ha],by rw [hu]⟩

theorem sum : Nonempty (OrthogonalSum R.space A.space U.space) := by
  have p : R.space.ε = A.space.ε ∧ R.space.ε = U.space.ε ∧
      R.space.d = A.space.d ∧ R.space.d = U.space.d := by
    rw [R.native.matched.eps,A.native.matched.eps,U.native.matched.eps,
      R.native.matched.d,A.native.matched.d,U.native.matched.d]
    unfold Polar.Lie.sign Polar.Lie.grading Polar.Lie.diagonal
    rcases h.kinds with ⟨hr,ha,hu⟩ | ⟨ha,hu⟩
    · rcases hr with hr|hr <;> rcases ha with ha|ha <;> rcases hu with hu|hu <;>
        rw [hr,ha,hu] <;> exact ⟨rfl,rfl,rfl,rfl⟩
    rw [← ha,← hu]
    exact ⟨rfl,rfl,rfl,rfl⟩
  apply Classification.orthogonal _ _ _ p.1 p.2.1 p.2.2.1 p.2.2.2
  · rw [R.native.matched.signature,A.native.matched.signature,U.native.matched.signature]
    exact h.left.symm
  · rw [R.native.matched.signature,A.native.matched.signature,U.native.matched.signature]
    exact h.right.symm

include a u r in
theorem inclusions (d : OrthogonalSum R.space A.space U.space) :
    ∃ (j : A.G →* R.G) (ι : U.G →* R.G),
      Continuous j ∧ Continuous ι ∧ Function.Injective j ∧ Function.Injective ι ∧
      (∀ g y, Commute (j g) (ι y)) ∧ ∀ g y,
      d.Diagonal (R.native.defining.data.rep (j g * ι y))
        (A.native.defining.data.rep g) (U.native.defining.data.rep y) := by
  obtain ⟨ha,hu⟩ := mp h
  obtain ⟨j,hj,hp,hi⟩ := first d a u r ha hu
  obtain ⟨ι,hι,hq,he⟩ := last d a u r ha hu
  refine ⟨j,ι,hj,hι,hi,he,commute d a u r hj hι hp hq,fun g y ↦ ?_⟩
  change d.Diagonal (R.matrix.rep (R.native.cover.proj (j g * ι y))) _ _
  rw [joint d hp hq]
  exact matrix_eq d _ _

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
