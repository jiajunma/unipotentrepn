import CombUnipotent.Theory.SiegelCircleAction

/-! # Circle elements in the registered quadruple of groups -/

noncomputable section

namespace BMSZ.Theory.SiegelCircle
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open SiegelRankOne
variable {s : Kind} {xs : DualPart} {A U R : ClassicalGroup} {q : Orbit.Signs}
  (F : ClassicalGroup.Family A U R s xs q)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2) (i : Cases s xs)

include hc hk

theorem definite : Definite (F.S i).space (direction i) := by
  have he := (F.S i).native.matched.signature.trans
    ((F.signs i).trans (congrArg Prod.fst (recover hc hk i).symm))
  unfold Definite
  rw [he]
  cases direction i <;> decide

include F i hs in
theorem grade_dim : R.space.gradingSignature.1 = 2 := by
  have hv : (0 : _root_.ILS.MarkedCycle) ∈ Orbit.MYD.fibreSpan s.dual
      (DualPart.momentDescent xs (q.1+q.2)) q := Submodule.zero_mem _
  have h := F.split hs hv i
  have e := h.ambient
  rw [ActualMargins.half,(F.kind i).trans hc] at e
  change A.sig.dim + _ = (F.S i).sig.dim at e
  rw [R.native.matched.signature]
  change R.sig.p = _
  rw [(F.d i).signature.left,h.left,← add_assoc,add_comm A.sig.q]
  exact e.trans ((SiegelVacuum.size hs i F).trans hk)

omit hk in
include F i in
theorem grading : R.space.d = -1 := by
  rw [R.native.matched.d,Analysis.Polar.Lie.grading,large hc i F]

include hs in
theorem element {z : ℂ} (hz : conj z * z = 1) :
    ∃ k : R.native.K, Scalar R.space (R.native.defining.data.rep k.val) (angle (direction i) z) ∧
      SiegelSeed.vacuum (F.d i) k.val = z^2 := by
  obtain ⟨g,hk',hg⟩ := rotation (grading F hc i) (angle_unit (direction i) hz)
  obtain ⟨k,rfl⟩ := R.onto g
  have hd : gradeDet R.native.defining k = angle (direction i) z ^ 2 := by
    refine (determinant hk' hg).trans ?_
    exact congrArg (angle (direction i) z ^ ·) (grade_dim F hs hc hk i)
  refine ⟨⟨k,hk'⟩,hg,?_⟩
  change SiegelSeed.vacuum (F.d i) k = z^2
  rw [SiegelSeed.compact_value _ (F.phase i) hk',
    (F.phase i).large.standard.line.det (.inr (large hc i F)) _ hk',
    signed hc hk,hd,signed_angle hz]

end BMSZ.Theory.SiegelCircle
