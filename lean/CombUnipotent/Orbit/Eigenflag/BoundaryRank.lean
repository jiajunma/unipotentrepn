import CombUnipotent.Orbit.Eigenflag.SinglePair
import CombUnipotent.Orbit.FullLevi

/-! # Rank bounds for every middle stratum in the central fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

omit [FiniteDimensional ℂ V] in
/-- The outer block is zero on the full central incidence. -/
theorem admissible.outer_rank (h : admissible C T xs k P) (i : ℕ) :
    finrank ℂ (P.map (T ^ i)) = ranks [k] i := by
  have hi (x) (hx : x ∈ P) : T x ∈ P := (mem_ker.mp (h.2.2.1 hx)).symm ▸ P.zero_mem
  have he : T.restrict hi = 0 := by
    ext x
    exact mem_ker.mp (h.2.2.1 x.prop)
  rw [HalfFlag.restrict_rank hi,he]
  exact zero_columns h.2.1 i

theorem admissible.raw_rank (h : admissible C T xs k P)
    (ht : T ∈ C.g) (hs : xs.SortedGE) (i : ℕ) :
    powerRank T i ≤ ranks (glRaw xs [k]) i := by
  have hb : [k].SortedGE := by
    simp
    intro i
    exact Fin.elim0 i
  obtain ⟨a,b,c,rfl,he⟩ := distribute hs hb i
  rw [he,← h.outer_rank,← h.outer_rank]
  exact (Levi.bound ht P a b c).1.trans
    (Nat.add_le_add_right (Nat.add_le_add_left (h.2.2.2 b) _) _)

theorem admissible.nilpotent (h : admissible C T xs k P)
    (ht : T ∈ C.g) (hs : xs.SortedGE) : T^(glRaw xs [k]).length = 0 := by
  have hm := h.raw_rank ht hs (glRaw xs [k]).length
  rw [ranks_end le_rfl] at hm
  exact range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hm))

end BMSZ.Orbit.Eigenflag
