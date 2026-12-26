import CombUnipotent.Orbit.LeviLift
import CombUnipotent.Orbit.LeviTransitivity
import CombUnipotent.Orbit.ComplexLevi
import CombUnipotent.Orbit.PairLine

/-! # Attainment of the classical collapse with prescribed Levi blocks -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs bs : DualPart} {o : Bool} {k : ℕ}

/-- The error in collapse is at most one. The GL term occurs twice,
so it cannot be smaller than prescribed when the residual block is fixed. -/
theorem outer_lower (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE)
    (hr : ∀ j, residualRank C T P j = ranks xs j) (i : ℕ) :
    ranks bs i ≤ finrank ℂ (P.map (T^i)) := by
  let j := cut xs bs i
  have hm := merge_rank (i := i) (j := j) hs hb le_rfl (cut_mono hs hb i.le_succ)
  have hd := repaired_close (sorted_iff_convex.mp (glRaw_sorted xs bs)) o (2*i+j)
  rw [← collapse_ranks (glRaw_sorted _ _),hm] at hd
  have hl := (bound ht P i j i).1
  rw [show i+(j+i) = 2*i+j by omega,hr] at hl
  change 2*ranks bs i + ranks xs j ≤ ranks (glInduce o xs bs) (2*i+j) + 1 at hd
  have he : powerRank T (2*i+j) = ranks (glInduce o xs bs) (2*i+j) := hc _
  omega

theorem block_of_upper (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (hi : ∀ x ∈ P, T x ∈ P)
    (hr : ∀ j, residualRank C T P j = ranks xs j)
    (hu : ∀ i, finrank ℂ (P.map (T^i)) ≤ ranks bs i) :
    HasColumns (T.restrict hi) bs := by
  intro i
  rw [← HalfFlag.restrict_rank]
  exact le_antisymm (hu i) (outer_lower ht hc hs hb hr i)

open Isotropic

theorem lift_flag (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs (k::bs)))
    (hs : xs.SortedGE) (hb : (k::bs).SortedGE) (he : Isotropic C P)
    (h : Flag C T (glInduce o xs bs) [k] P)
    {Q : Submodule ℂ (middle C P)}
    (hq : Flag he.adapted.space (he.mid ht h.invariant) xs bs Q) :
    Flag C T xs (k::bs) (enlarge Q) := by
  have hi := he.enlarge_invariant ht h.invariant hq.invariant
  have hr (j) : residualRank C T (enlarge Q) j = ranks xs j :=
    (he.enlarge_residual ht h.invariant Q j).trans (hq.residual j)
  refine ⟨he.enlarge_null hq.null,hi,block_of_upper ht hc hs hb hi hr ?_,hr⟩
  rintro (_|i)
  · rw [pow_zero,show (1 : Module.End ℂ V) = LinearMap.id from rfl,Submodule.map_id,
      he.enlarge_dim,ranks_zero,List.sum_cons,hq.block.size]
    have hh := h.block.size
    simp only [List.sum_singleton] at hh
    rw [hh]
  · have ha := (rank_image ((enlarge Q).map (T^i)) P T).1
    have hz := h.outer 1
    rw [pow_one,ranks_cons,ranks_nil] at hz
    rw [← Submodule.map_comp,← Module.End.mul_eq_comp,← pow_succ',hz,add_zero,
      he.enlarge_mod ht h.invariant,hq.outer] at ha
    exact ha

/-- In every matrix with the collapsed Jordan diagram one can find
an inducing flag. This includes zero GL columns and arbitrary gaps. -/
theorem cm_flag (hp : Partition o xs) (hb : bs.SortedGE) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs bs)) : ∃ P, Flag C T xs bs P := by
  induction bs generalizing V with
  | nil =>
    rw [glInduce_nil hp] at hc
    exact ⟨_,flag ht (by rw [glRaw_nil hp.sorted]; exact hc) hp.sorted hb⟩
  | cons k bs ih =>
    have hh : HasColumns T (glInduce o (glInduce o xs bs) [k]) :=
      fun i ↦ (hc i).trans (induction_step o xs k bs i)
    obtain ⟨P,h⟩ := single_flag (glInduce_spec hp bs).valid ht hh
    obtain ⟨D,hd,he⟩ := h.null.compatible
    have ht' : T ∈ D.g := by intro x y; rw [hd]; exact ht x y
    have h' := h.change_form hd
    obtain ⟨Q,hq⟩ := ih (sorted_cons.mp hb).2 (he.mid_skew ht' h'.invariant)
      (he.mid_columns ht' h')
    exact ⟨_,(lift_flag ht' hc hp.sorted hb he h' hq).change_form hd.symm⟩

end BMSZ.Orbit.Levi
