import CombUnipotent.LeviExtension.PencilDoubleWitness

/-! # The signed number of pairwise separated velocities in the doubled family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open BMSZ.Orbit.Eigenflag Levi SYD BMSZ.Analysis ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] {T : End ℂ V} {s : Kind} {k : ℕ} {E : SYD} {D : ILS} {xs : DualPart} {n : ℕ}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The signed number of pairwise separated velocities in the doubled family -/
theorem doubled_pencil_velocities
    (h : Good s xs n)
    (hp : Partition (orthogonal s) xs)
    (hn : 2 ≤ xs.sum)
    (hy : Permitted s.dual (kappa s xs.sum n) E)
    (hc : first (cols E) = first (momentDescent xs n))
    (hr : RowType Q s.dual 0) (ht : T ∈ Q.p) (hf : Fits Q T D) :
    ∃ (Λ : Type) (_ : Fintype Λ) (A : Λ → End ℂ V),
      Fintype.card Λ =
        (if exceptional (orthogonal s.dual) (kappa s xs.sum n) (cols E) then
          (if value D.unmark (position (cols E) (kappa s xs.sum n)) = eqPair 1 then 2 else 0) else 1) ∧
      (∀ i, A i ∈ Q.p) ∧ (∀ i x, T (A i x) = 0) ∧ (∀ i x, A i (T x) = 0) ∧
      (∀ i, if exceptional (orthogonal s.dual) (kappa s xs.sum n) (cols E) then
        ∃ u v : V, T u = 0 ∧ T v = 0 ∧ Q.S u = v ∧ Q.B u u = 0 ∧ Q.B v v = 0 ∧
          Q.B u v = 1 ∧ (A i = ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) ∨
            A i = -((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V))
       else A i = 0) ∧
      ∀ i j, i ≠ j → ∀ Z : End ℂ V, A i - A j ≠ ⁅Z,T⁆ := by
  classical
  by_cases he : exceptional (orthogonal s.dual) (kappa s xs.sum n) (cols E) = true
  · by_cases hs : value D.unmark (position (cols E) (kappa s xs.sum n)) = eqPair 1
    · obtain ⟨u, v, A, hu, hv, hSu, huu, hvv, huv, hA, hAp, hAu, hAv, hTA, hAT,
          hsep1, hsep2⟩ := pencil_double_witness h hp hn hy hc he hr ht hf hs
      refine ⟨Bool, inferInstance,
        fun b : Bool => match b with | true => A | false => -A,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_pos he, if_pos hs]
        simp
      · intro i
        cases i with
        | false => exact Q.p.neg_mem hAp
        | true => exact hAp
      · intro i x
        cases i <;> simp [hTA]
      · intro i x
        cases i <;> simp [hAT]
      · intro i
        rw [if_pos he]
        cases i with
        | false =>
          refine ⟨u, v, hu, hv, hSu, huu, hvv, huv, Or.inr ?_⟩
          rw [hA]
        | true =>
          exact ⟨u, v, hu, hv, hSu, huu, hvv, huv, Or.inl hA⟩
      · intro i j hij Z
        cases i with
        | false =>
          cases j with
          | false => exact (hij rfl).elim
          | true => simpa using hsep2 Z
        | true =>
          cases j with
          | false => simpa using hsep1 Z
          | true => exact (hij rfl).elim
    · refine ⟨Empty, inferInstance, Empty.elim, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [if_pos he, if_neg hs]
        simp
      · intro i
        exact i.elim
      · intro i x
        exact i.elim
      · intro i x
        exact i.elim
      · intro i
        exact i.elim
      · intro i j hij Z
        exact i.elim
  · refine ⟨PUnit, inferInstance, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [if_neg he]
      rfl
    · intro i
      exact Q.p.zero_mem
    · intro i x
      simp
    · intro i x
      simp
    · intro i
      rw [if_neg he]
    · intro i j hij Z
      cases i
      cases j
      exact (hij rfl).elim

end BMSZ.Theory.LeviExtension.Effective
