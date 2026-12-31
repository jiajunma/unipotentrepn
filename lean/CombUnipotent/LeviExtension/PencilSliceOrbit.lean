import CombUnipotent.LeviExtension.PencilSliceRange
import CombUnipotent.LeviExtension.PencilSliceSign
import CombUnipotent.LeviExtension.PencilInducedFormula
import CombUnipotent.LeviExtension.PencilLimitAmbient
import CombUnipotent.LeviExtension.PencilLimitRange

/-! # A complete signed alternative at a fitted doubled target -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A complete signed alternative at a fitted doubled target -/
theorem pencil_slice_orbit
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hn : 2 ≤ xs.sum) (hq : quaternionic ξ → xs.sum % 2 = 0 ∧ j % 2 = 0)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p) (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D) :
    ∃ Y : SYD, cols Y = momentDescent xs j ∧ Permitted ξ.dual (kappa ξ xs.sum j) Y ∧
      ((exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols Y) = true → value D.unmark (position (cols Y) (kappa ξ xs.sum j)) = eqPair 1) →
        ∃ c ∈ choices ξ.dual (kappa ξ xs.sum j) Y, point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c)) := by
  obtain ⟨U, he, hy⟩ := pencil_slice_range h hp hn hq hr ht hc hf
  by_cases hs : (exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols U) = true →
    value D.unmark (position (cols U) (kappa ξ xs.sum j)) = eqPair 1)
  · obtain ⟨htD, hshape⟩ := pencil_slice_sign hr ht hc hf
    have hu : first (cols U) = first (momentDescent xs j) := congrArg first he
    have hg := pencil_limit_range h hp hu
    have hshape' : HasShape D.unmark (induceComplex ξ.dual (kappa ξ xs.sum j) (cols U)) := by
      rw [he]
      exact hshape
    have hs0 : exceptional (orthogonal ξ.dual) (kappa ξ xs.sum j) (cols U) = true →
        value D.unmark 0 = eqPair 1 :=
      fun hx => (pencil_limit_ambient h hp hn hy hu hr hs hx).2.2
    obtain ⟨Y, he', hy', c, hc', hpt⟩ :=
      pencil_induced_formula hy hg htD hshape' hs0
    exact ⟨Y, he'.trans he, hy', fun _ => ⟨c, hc', hpt⟩⟩
  · exact ⟨U, he, hy, fun hA => (hs hA).elim⟩

end BMSZ.Theory.LeviExtension.Effective
