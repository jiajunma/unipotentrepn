import CombUnipotent.Theory.MixedBoundOrbitClassical

/-! # The full invariant character and Duflo ideal at a good-parity row -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module MixedBound GoodOscillator
open scoped Classical

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (P : Central.Parameters D S)
  (h : OrbitInput S.rows (root S.sig.kind))
  (u : OrbitFrame S) (v : Realization S.toClassicalGroup S.dirs)

include h

omit [LocalAssumptions D] in
theorem zero_pfaffian : P.χ P.F.w = 0 := by
  have he := P.coordinate
  split at he
  · rename_i hD
    have ht : root S.sig.kind = .D := by
      rcases hD.1 with hh|hh <;> rw [hh] <;> rfl
    rw [ht] at h
    have heven : S.rows.sum % 2 = 0 := by simpa using h.dualOrbit.size
    have hz : Pfaffian.value S.rows = 0 := by
      by_contra hne
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil S.rows hD.2
      have ho : x % 2 = 1 := h.row_mod x hx
      have hh := (Pfaffian.very_even _ heven).mp hne x hx
      omega
    rw [hz,zero_pow (by decide)] at he
    exact sq_eq_zero_iff.mp he
  exact sq_eq_zero_iff.mp he

omit [LocalAssumptions D] in
theorem fixed_character : P.F.other P.χ = P.χ :=
  (P.F.fixed_iff _).mpr (zero_pfaffian P h)

theorem branches : P.right = P.left := by
  rw [Central.Parameters.right,Central.Parameters.left,fixed_character P h]

theorem stable_ideal : P.ideal = P.left := P.equal (zero_pfaffian P h)

theorem stable_maximal (A : P.F.Action S.space.isometryGroup) (I : TwoSidedIdeal S.R) :
    Maximal (A.Admissible P.χ) I ↔ I = P.left := by
  rw [P.equation I A,branches P h,inf_idem]

end BMSZ.Theory.BVDual
