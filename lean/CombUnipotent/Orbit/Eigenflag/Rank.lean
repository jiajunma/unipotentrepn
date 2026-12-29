import CombUnipotent.Orbit.PairLine

/-! # The two sharp rank bounds force the bottom and lift conditions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- A point of the central incidence over the closure of the middle
orbit. The ranks allow all lower strata of the middle space. -/
def admissible (C : ClassicalSpace V) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) (P : Submodule ℂ V) : Prop :=
  C.Null P ∧ finrank ℂ P = k ∧ P ≤ ker T ∧ ∀ i, residualRank C T P i ≤ ranks xs i

/-- The rank lost on the quotient is the sum of the two intersections,
one for each end of the isotropic flag. -/
theorem lost_rank (ht : T ∈ C.g) (P : Submodule ℂ V) (i : ℕ) :
    residualRank C T P i + finrank ℂ ((C.B.orthogonal P).map (T^i) ⊓ P : Submodule ℂ V) +
      finrank ℂ (range (T^i) ⊓ P : Submodule ℂ V) = powerRank T i := by
  rw [residualRank,modDim_inf,← range_mod ht,modDim_inf]
  rfl

/-- Equality at the early rank forces the lift condition on the
level pairing. This also forces the upper inclusion of the flag. -/
theorem forced_lift (ht : T ∈ C.g) (h : admissible C T xs k P)
    (he : powerRank T i = ranks xs i + 2*k) :
    P ≤ (C.B.orthogonal P).map (T^i) := by
  let U := (C.B.orthogonal P).map (T^i)
  have hm := lost_rank ht P i
  have ha := Submodule.finrank_mono (inf_le_right : U ⊓ P ≤ P)
  have hb := Submodule.finrank_mono (inf_le_right : range (T^i) ⊓ P ≤ P)
  have hr := h.2.2.2 i
  have hd := h.2.1
  change residualRank C T P i + finrank ℂ (U ⊓ P : Submodule ℂ V) +
    finrank ℂ (range (T^i) ⊓ P : Submodule ℂ V) = powerRank T i at hm
  have eq : U ⊓ P = P := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
  exact inf_eq_right.mp eq

/-- Equality two powers later forces all long bottoms into the flag. -/
theorem forced_bottom (ht : T ∈ C.g) (h : admissible C T xs k P)
    (he : powerRank T (i+2) = ranks xs i) :
    level T (i+1) ≤ P := by
  have hz : P.map T = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact mem_ker.mp (h.2.2.1 hv)
  have hh := Levi.bound ht P 1 i 1
  rw [pow_one,hz,finrank_bot,zero_add,add_zero,show 1+(i+1) = i+2 by omega,he] at hh
  exact hh.2 (le_antisymm hh.1 (h.2.2.2 i))

end BMSZ.Orbit.Eigenflag
