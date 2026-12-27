import CombUnipotent.CountingProof.QuaternionicExtended

/-! # The descended cycle in Construction (11.37)

On a nonempty dual partition of type D*, both descents have type C* on the tail.
Removing the initial equal pair preserves and reflects equality of cycles.
-/

namespace Quaternionic
open DualPart BMSZ.Orbit.SYD

variable {x : ℕ} {xs : DualPart} (h : OrbitInput (x :: xs) .D)

/-- Column descent on the original extended paintings. -/
def descendExtD : ExtD (x :: xs) ≃ ExtC xs :=
  ((reduceD h).trans (descentD (input_D h).tail.separated (input_D h).left)).trans
    (reduceC h.tail).symm

theorem descendExtD_rows (t : ExtD (x :: xs)) :
    rowsOfD h t = eqPair (leading (x :: xs) - first (heights xs).b) ::
      rowsOfC h.tail (descendExtD h t) := by
  let d := descentD (input_D h).tail.separated (input_D h).left
  have ht : reduceC h.tail (descendExtD h t) = d (reduceD h t) :=
    (reduceC h.tail).apply_symm_apply _
  simp only [rowsOfD, rowsOfC, Function.comp_apply, evalD_eq, evalC_eq, signedD_step]
  rw [ht]
  rfl

/-- Equation (11.37) and its converse, including equality modulo terminal zeros. -/
theorem descendExtD_basis_iff (t u : ExtD (x :: xs)) :
    basis (rowsOfD h t) = basis (rowsOfD h u) ↔
      basis (rowsOfC h.tail (descendExtD h t)) = basis (rowsOfC h.tail (descendExtD h u)) := by
  rw [basis_iff, basis_iff, descendExtD_rows, descendExtD_rows]
  exact ⟨fun he ↦ point_tail he, fun he ↦ point_cons he _⟩

/-- The common cycle has the descended shape. Its signature gives Proposition 11.19. -/
theorem eq_11_37 {t u : ExtD (x :: xs)} (he : basis (rowsOfD h t) = basis (rowsOfD h u)) :
    let d := descendExtD h
    let L := basis ∘ rowsOfC h.tail
    L (d t) = L (d u) ∧ L (d t) ∈ Diagrams .Cstar (bvCols xs .C) ∧
      (reduceC h.tail (d t)).sign = (reduceC h.tail (d u)).sign := by
  have hc := (descendExtD_basis_iff h t u).mp he
  have hv := (full_C h.tail).valid (descendExtD h t)
  refine ⟨hc, ⟨_, hv.1, hv.2, rfl⟩, ?_⟩
  exact ((full_C h.tail).signature _).symm.trans
    ((fc_sig_congr (basis_iff.mp hc)).2.trans ((full_C h.tail).signature _))

end Quaternionic
