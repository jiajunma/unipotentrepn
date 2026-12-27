import CombUnipotent.Unitary.StringIndex

/-! # All unitary signed rows are realized and read back exactly -/

noncomputable section

namespace BMSZ.TypeA.Induction.String
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.StringSpace
open BMSZ.Orbit.OrthogonalFamily Module LinearMap
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Hermitian V} {n l : ℕ}

/-- The weighted sum of the primitive ranks and the unused tails is
the dimension, even before knowing a nilpotency bound. -/
theorem dimension [FiniteDimensional ℂ V] {T : Module.End ℂ V}
    (h : Adjoint Q T) (l : ℕ) :
    (∑ i : Fin l, (i.val+1) * ((h.pair i).1 + (h.pair i).2)) +
      l * column T l + powerRank T l = finrank ℂ V := by
  induction l with
  | zero =>
    rw [powerRank,pow_zero,show (1 : Module.End ℂ V) = LinearMap.id from rfl,range_id]
    simp
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih,rank_step T l,← h.pair_size l]
    ring

variable (M : Fin l → RowModel)

theorem exact_size : X M ^ l = 0 ∧ ∀ i : Fin l,
    (model M).pair i.val = (M i).space.gradingSignature := by
  have hle (i : Fin l) (_ : i ∈ Finset.univ) :
      (i.val+1) * finrank ℂ (M i).V ≤
        (i.val+1) * (((model M).pair i).1 + ((model M).pair i).2) := by
    obtain ⟨hp,hq⟩ := dominates M i
    rw [← (M i).space.gradingSignature_sum]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hp hq)
  have hi := Finset.sum_le_sum hle
  have hs := dimension (model M) l
  have hd : (∑ i : Fin l, (i.val+1) * finrank ℂ (M i).V) = finrank ℂ (space M) :=
    decomposition_size (M := fun i ↦ (M i).V) (LinearEquiv.refl ℂ (space M))
  have he : (∑ i : Fin l, (i.val+1) * finrank ℂ (M i).V) =
      ∑ i : Fin l, (i.val+1) * (((model M).pair i).1 + ((model M).pair i).2) := by omega
  refine ⟨range_eq_bot.mp (Submodule.finrank_eq_zero.mp (show powerRank (X M) l = 0 by omega)),?_⟩
  intro i
  have hc := (Finset.sum_eq_sum_iff_of_le hle).mp he i (Finset.mem_univ i)
  have hv := Nat.mul_left_cancel (Nat.succ_pos _) hc
  have ht := (M i).space.gradingSignature_sum
  obtain ⟨hp,hq⟩ := dominates M i
  exact Prod.ext (by omega) (by omega)

def blocks (E : SYD) (i : Fin E.length) := basic (E.get i)

theorem realize (E : SYD) : (model (blocks E)).read E.length = E := by
  let m := model (blocks E)
  apply List.ext_getElem (by rw [Adjoint.read,Adjoint.read_length])
  intro i hi hi'
  have he := (exact_size (blocks E)).2 ⟨i,hi'⟩
  have hv := m.read_value (exact_size (blocks E)).1 i
  unfold m at hv
  rw [value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at hv
  exact hv.trans (he.trans (basic_signature (E.get ⟨i,hi'⟩)))

theorem columns (E : SYD) : HasColumns (X (blocks E)) E.cols := by
  have he := (model (blocks E)).read_columns (exact_size (blocks E)).1
  rwa [realize] at he

theorem signature (E : SYD) : (H (blocks E)).indices ⊤ = E.sig := by
  have he := (model (blocks E)).read_power (exact_size (blocks E)).1 0
  rw [realize,powers_zero] at he
  exact he.symm

end BMSZ.TypeA.Induction.String
