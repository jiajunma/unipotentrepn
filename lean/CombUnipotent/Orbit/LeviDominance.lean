import CombUnipotent.Orbit.LeviBound
import CombUnipotent.Orbit.LeviMerge
import CombUnipotent.Orbit.ComplexPartition

/-! # Every matrix above given Levi blocks lies below the classical collapse -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace HalfFlag

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs bs : DualPart} {o : Bool}

namespace Flag
variable (h : Flag C T xs bs P)
include h

omit [FiniteDimensional ℂ V] in
theorem outer (i : ℕ) : finrank ℂ (P.map (T^i)) = ranks bs i := by
  rw [restrict_rank h.invariant]
  exact h.block i

theorem size : (glRaw xs bs).sum = finrank ℂ V := by
  have hp : P ≤ C.B.orthogonal P := fun _ hy _ hx ↦ h.null _ hx _ hy
  have hi := modDim_inf (C.B.orthogonal P) P
  have hr := h.residual 0
  rw [residualRank,pow_zero,show (1 : Module.End ℂ V) = LinearMap.id from rfl,
    Submodule.map_id,ranks_zero] at hr
  rw [inf_eq_right.mpr hp,hr] at hi
  rw [glRaw_sum,h.block.size]
  have := C.dim_perp P
  omega

theorem raw_bound (ht : T ∈ C.g) (hs : xs.SortedGE) (hb : bs.SortedGE) (i : ℕ) :
    powerRank T i ≤ ranks (glRaw xs bs) i := by
  obtain ⟨a,b,c,rfl,he⟩ := distribute hs hb i
  rw [he,← h.outer,← h.outer,← h.residual]
  exact (bound ht P a b c).1

theorem kill (ht : T ∈ C.g) (hs : xs.SortedGE) (hb : bs.SortedGE) :
    T^(glRaw xs bs).length = 0 := by
  have hr := h.raw_bound ht hs hb (glRaw xs bs).length
  rw [ranks_end le_rfl] at hr
  exact range_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hr))

theorem collapse_bound (ht : T ∈ C.g) (he : C.ε = if o then 1 else -1)
    (hp : Partition o xs) (hb : bs.SortedGE) (i : ℕ) :
    powerRank T i ≤ ranks (glInduce o xs bs) i := by
  have hc := nilpotent_columns (h.kill ht hp.sorted hb)
  have hm := glInduce_spec hp bs
  have hl := hc.size.trans h.size.symm
  have hd := hm.greatest _ (hc.partition ht he) hl ((dominates_iff_ranks hl.symm).mpr (by
    intro j
    rw [← hc j]
    exact h.raw_bound ht hp.sorted hb j))
  rw [hc i]
  exact (dominates_iff_ranks (hm.size.trans hl.symm)).mp hd i

/-- At the raw maximum every GL pair forces an intrinsic piece of P. -/
theorem forced (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (i : ℕ) :
    ker (T^i) ⊓ range (T^(i+cut xs bs i)) ≤ P := by
  rw [Nat.add_comm i (cut xs bs i)]
  apply (bound ht P i _ i).2
  rw [h.outer,h.residual,show i+(cut xs bs i+i) = 2*i+cut xs bs i by omega]
  have hm := merge_rank hs hb (i := i) le_rfl (cut_mono hs hb i.le_succ)
  rw [hc]
  change ranks (glRaw xs bs) _ = _
  omega

end Flag
end BMSZ.Orbit.Levi
