import CombUnipotent.Orbit.HalfFlag

/-! # The Jordan columns on the canonical subspace -/

noncomputable section

namespace BMSZ.Orbit.HalfFlag
open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {P : Submodule ℂ V}

def block (T : Module.End ℂ V) := T.restrict (invariant T)

theorem restrict_power (h : ∀ x ∈ P, T x ∈ P) (i : ℕ) (x : P) :
    (T^i) x = (((T.restrict h)^i) x).val :=
  intertwine_pow (T := T.restrict h) (U := T) (f := P.subtype) (fun _ ↦ rfl) i x

theorem block_power (T : Module.End ℂ V) (i : ℕ) (x : space T) :
    (T^i) x = ((block T ^ i) x).val := restrict_power (invariant T) i x

theorem restrict_image (h : ∀ x ∈ P, T x ∈ P) (i : ℕ) :
    P.map (T^i) = (range (T.restrict h ^ i)).map P.subtype := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,⟨⟨x,hx⟩,rfl⟩,(restrict_power h i ⟨x,hx⟩).symm⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,x.prop,restrict_power h i x⟩

theorem restrict_rank (h : ∀ x ∈ P, T x ∈ P) (i : ℕ) :
    finrank ℂ (P.map (T^i)) = powerRank (T.restrict h) i := by
  rw [restrict_image h,Submodule.finrank_map_subtype_eq]; rfl

variable [FiniteDimensional ℂ V]

theorem slice (T : Module.End ℂ V) (i j : ℕ) :
    powerRank T (i+j) + finrank ℂ (ker (T^i) ⊓ range (T^j) : Submodule ℂ V) =
      powerRank T j := by
  rw [powerRank,pow_add,Module.End.mul_eq_comp,range_comp]
  exact Parabolic.dim_image _ _

omit [FiniteDimensional ℂ V] in
theorem overlap (T : Module.End ℂ V) (i : ℕ) :
    stage T i ⊓ piece T (i+1) = ker (T^i) ⊓ range (T^(i+1)) := by
  refine le_antisymm (inf_le_inf (stage_ker T i) inf_le_right) ?_
  exact le_inf ((inf_le_inf_left _ (image_pow_le T i.le_succ)).trans (piece_le T i))
    (inf_le_inf_right _ (ker_up T i.le_succ))

theorem stage_step (T : Module.End ℂ V) (i : ℕ) :
    finrank ℂ (stage T (i+1)) = finrank ℂ (stage T i) + column T (2*i+1) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (stage T i) (piece T (i+1))
  rw [overlap,← stage.eq_2,Nat.succ_eq_add_one,piece] at h
  have h₁ := slice T i (i+1)
  have h₂ := slice T (i+1) (i+1)
  rw [show i + (i+1) = 2*i+1 by omega] at h₁
  rw [show i+1 + (i+1) = 2*i+1+1 by omega] at h₂
  have h₃ := rank_step T (2*i+1)
  omega

theorem rank_stage (T : Module.End ℂ V) (i : ℕ) :
    powerRank (block T) i + finrank ℂ (stage T i) = finrank ℂ (space T) := by
  have h := Parabolic.dim_image (space T) (T^i)
  rw [restrict_rank (invariant T),inf_comm,space_inf] at h
  exact h

/-- Columns of the restriction have indices 2,4,6,... in one-based notation. -/
theorem column_block (T : Module.End ℂ V) (i : ℕ) :
    column (block T) i = column T (2*i+1) := by
  have h := rank_stage T i
  rw [rank_step] at h
  have g := rank_stage T (i+1)
  rw [stage_step] at g
  omega

omit [FiniteDimensional ℂ V] in
theorem nilpotent (h : IsNilpotent T) : IsNilpotent (block T) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨l,?_⟩
  ext x
  rw [← block_power,hl]
  rfl

theorem of_height {xs : DualPart} (h : IsNilpotent T)
    (he : ∀ i, xs.getD i 0 = column T i) : HasColumns T xs := by
  obtain ⟨l,hl⟩ := h
  intro i
  obtain ⟨n,hi,hl',hx⟩ : ∃ n : ℕ, i ≤ n ∧ l ≤ n ∧ xs.length ≤ n :=
    ⟨i+l+xs.length,by omega,by omega,by omega⟩
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [powerRank,pow_eq_zero_of_le (by omega) hl,range_zero,finrank_bot,List.drop_eq_nil_of_le
      (by omega),List.sum_nil]
  | of_succ i _ ih => rw [rank_step,drop_step,he,ih]

end BMSZ.Orbit.HalfFlag
