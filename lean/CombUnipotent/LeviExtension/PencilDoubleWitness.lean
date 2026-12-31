import CombUnipotent.LeviExtension.PencilDoubleCenter
import CombUnipotent.LeviExtension.PencilShortModel
import CombUnipotent.LeviExtension.PencilShortLeft
import CombUnipotent.LeviExtension.PencilShortRight
import CombUnipotent.LeviExtension.PencilShortSeparation
import CombUnipotent.LeviExtension.PencilShortTangent
import CombUnipotent.LeviExtension.PencilPlaneSign
import CombUnipotent.LeviExtension.PencilDoubleSeparation

/-! # The double witness gives the pencil pair and both separation clauses -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Eigenflag Levi SYD BMSZ.Analysis ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {s : Kind} {k : ℕ} {E : SYD} {D : ILS} {xs : DualPart} {n : ℕ}

/-- The double witness gives the pencil pair and both separation clauses. -/
theorem pencil_double_witness (h : Good s xs n) (hp : Partition (orthogonal s) xs) (hn : 2 ≤ xs.sum) (hy : Permitted s.dual (kappa s xs.sum n) E) (hc : first (cols E) = first (momentDescent xs n)) (he : exceptional (orthogonal s.dual) (kappa s xs.sum n) (cols E) = true) (hr : RowType Q s.dual 0) (ht : T ∈ Q.p) (hf : Fits Q T D) (hs : value D.unmark (position (cols E) (kappa s xs.sum n)) = eqPair 1) : ∃ (u v : V) (A : End ℂ V), T u = 0 ∧ T v = 0 ∧ Q.S u = v ∧ Q.B u u = 0 ∧ Q.B v v = 0 ∧ Q.B u v = 1 ∧ A = ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) ∧ A ∈ Q.p ∧ A u = u ∧ A v = -v ∧ (∀ x : V, T (A x) = 0) ∧ (∀ x : V, A (T x) = 0) ∧ (∀ Z : End ℂ V, A - (-A) ≠ ⁅Z,T⁆) ∧ (∀ Z : End ℂ V, -A - A ≠ ⁅Z,T⁆) := by
  have hj : position (cols E) (kappa s xs.sum n) = 0 := by
    try exact (pencil_double_center h hp hn hy hc he).2
    all_goals
      have htop1 := top_position hy.typed.partition.sorted hy.positive (permitted_second hy)
      have htop2 := top_position (h.descent hp).sorted (h.kappa_pos hp.sorted hn) (h.kappa_ge hp.sorted)
      have hcenter : _ := by
        apply pencil_double_center
        all_goals assumption
      have hexm : exceptional (orthogonal s.dual) (kappa s xs.sum n) (momentDescent xs n) = true := by
        grind
      have hsep0 := (pencil_double_separation h hp hn hexm).2
      grind
  obtain ⟨hε, hd⟩ := pencil_short_ambient (hr := hr) (hp := hy) (he := he) (hj := hj)
  have hs0 : value D.unmark 0 = eqPair 1 := by
    simpa [hj] using hs
  obtain ⟨u, v, hTu, hTv, hS, hBu, hBv, hBuv⟩ :=
    pencil_short_model (hr := hr) (hp := hy) (ht := ht) (hf := hf) (he := he) (hj := hj) (hs := hs0)
  have hAp := pencil_plane_sign (Q := Q) (u := u) (v := v) (he := hε) (hd := hd) (hs := hS)
  have hdiag := pencil_plane_diagonal (Q := Q) (u := u) (v := v) (he := hε) (hu := hBu) (hv := hBv) (hp := hBuv)
  have hleft := pencil_short_left (Q := Q) (T := T) (u := u) (v := v) (hu := hTu) (hv := hTv)
  have hright := pencil_short_right (Q := Q) (T := T) (u := u) (v := v) (ht := ht) (hu := hTu) (hv := hTv)
  have hsep := pencil_short_separation (Q := Q) (T := T) (u := u) (v := v) (he := hε) (ht := ht) (hu := hTu) (hv := hTv) (hx := hBu) (hy := hBv) (hp := hBuv)
  have htan := pencil_short_tangent (Q := Q) (T := T) (u := u) (v := v) (he := hε) (ht := ht) (hu := hTu) (hv := hTv) (hx := hBu) (hy := hBv) (hp := hBuv)
  exact ⟨u, v, (Q.B v).smulRight u - (Q.B u).smulRight v, hTu, hTv, hS, hBu, hBv, hBuv, rfl, hAp, hdiag.1, hdiag.2, hleft, hright, hsep, htan⟩

end BMSZ.Theory.LeviExtension.Effective
