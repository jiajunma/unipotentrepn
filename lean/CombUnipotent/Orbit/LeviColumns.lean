import CombUnipotent.Orbit.LeviSpace

/-! # The GL block and uniqueness of its inducing subspace -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace
open HalfFlag (slice restrict_rank of_height)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {d : ℕ → ℕ}
  {P : Submodule ℂ V} {xs bs : DualPart}

theorem step (T : Module.End ℂ V) (hd : Monotone d) (i : ℕ) :
    finrank ℂ (space T d ⊓ ker (T^(i+1)) : Submodule ℂ V) =
      finrank ℂ (space T d ⊓ ker (T^i) : Submodule ℂ V) + column T (2*i+d (i+1)+1) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (space T d ⊓ ker (T^i)) (layer T d (i+1))
  rw [← next T hd,overlap T hd,layer] at h
  have h₁ := slice T i (i+1+d (i+1))
  have h₂ := slice T (i+1) (i+1+d (i+1))
  rw [show i+(i+1+d (i+1)) = 2*i+d (i+1)+1 by omega] at h₁
  rw [show i+1+(i+1+d (i+1)) = 2*i+d (i+1)+1+1 by omega] at h₂
  have := rank_step T (2*i+d (i+1)+1)
  omega

def glBlock (T : Module.End ℂ V) (d : ℕ → ℕ) := T.restrict (invariant T d)

theorem gl_column (T : Module.End ℂ V) (hd : Monotone d) (i : ℕ) :
    column (glBlock T d) i = column T (2*i+d (i+1)+1) := by
  have hr (j : ℕ) : powerRank (glBlock T d) j +
      finrank ℂ (space T d ⊓ ker (T^j) : Submodule ℂ V) = finrank ℂ (space T d) := by
    rw [glBlock,← restrict_rank,inf_comm]
    exact Parabolic.dim_image _ _
  have h := hr i
  have g := hr (i+1)
  rw [rank_step] at h
  rw [step T hd] at g
  omega

theorem gl_columns (hc : HasColumns T (glRaw xs bs)) (hs : xs.SortedGE) (hb : bs.SortedGE) :
    HasColumns (glBlock T (cut xs bs)) bs := by
  have hn : IsNilpotent (glBlock T (cut xs bs)) := by
    obtain ⟨l,hl⟩ := hc.nilpotent
    refine ⟨l,?_⟩
    ext x
    rw [glBlock,← HalfFlag.restrict_power,hl]
    rfl
  refine of_height hn fun i ↦ ?_
  rw [gl_column T (cut_mono hs hb),← hc.height,pair_height hs hb i le_rfl]

theorem gl_rank (hc : HasColumns T (glRaw xs bs)) (hs : xs.SortedGE) (hb : bs.SortedGE) (i : ℕ) :
    finrank ℂ ((space T (cut xs bs)).map (T^i)) = ranks bs i := by
  rw [restrict_rank (invariant _ _)]
  exact gl_columns hc hs hb i

theorem Flag.unique (h : Flag C T xs bs P) (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) : P = space T (cut xs bs) :=
  (Submodule.eq_of_le_of_finrank_eq (space_le (h.forced ht hc hs hb))
    ((gl_columns hc hs hb).size.symm.trans h.block.size)).symm

end BMSZ.Orbit.Levi
