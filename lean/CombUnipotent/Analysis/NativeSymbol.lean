import CombUnipotent.Analysis.NativeLeading
import CombUnipotent.Analysis.IntegralFockGeneration

/-!
# The initial space of a stable subspace is a module over the moment polynomials

Only the degree-two symbol of the infinitesimal operator enters the
action on the initial space. This works for either member of a dual pair.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open MvPolynomial
open scoped Classical

variable {ι W : Type} [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)]
  {S : Submodule ℂ (Pol ι)} (h : MomentAction W ι)

include h

theorem creation_part (u : Coordinate W) (d : ℕ) (p : Pol ι) :
    homogeneousComponent d (creation u * p) =
      if 2 ≤ d then creation u * homogeneousComponent (d-2) p else 0 := by
  have aux (m : ℕ) (q : Slot ι m) :
      homogeneousComponent d (creation u * q.val) =
        if 2 ≤ d then creation u * homogeneousComponent (d-2) q.val else 0 := by
    have hv := (h.homogeneous u).mul ((mem_homogeneousSubmodule _ _).mp q.property)
    change IsHomogeneous (creation u * q.val) (2+m) at hv
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hv),
      homogeneousComponent_of_mem q.property]
    split_ifs <;> first | rfl | omega | rw [mul_zero]
  rw [← decompose p, Finset.mul_sum, map_sum, map_sum]
  simp_rw [aux]
  split <;> simp [*, Finset.mul_sum]

variable [Fintype ι]

theorem normal_degree (u : Coordinate W) (R : Tail ι) (p : Pol ι) (d : ℕ)
    (hp : p.totalDegree ≤ d) :
    (R.op (creation u) p).totalDegree ≤ d+2 ∧
    homogeneousComponent (d+2) (R.op (creation u) p) =
      creation u * homogeneousComponent d p := by
  have aux (m : ℕ) (q : Slot ι m) (hm : m ≤ d) :
      R.op (creation u) q.val ∈ restrictTotalDegree ι ℂ (d+2) ∧
      homogeneousComponent (d+2) (R.op (creation u) q.val) =
        creation u * homogeneousComponent d q.val := by
    rw [Tail.op_apply]
    constructor
    · apply Submodule.add_mem
      · have hv := (h.homogeneous u).mul ((mem_homogeneousSubmodule _ _).mp q.property)
        exact (mem_restrictTotalDegree _ _ _).mpr ((degree_le hv).trans (by omega))
      exact (mem_restrictTotalDegree _ _ _).mpr ((R.degree m q).trans (by omega))
    rw [map_add, homogeneousComponent_eq_zero _ _ ((R.degree m q).trans_lt (by omega)),
      add_zero, creation_part h u]
    simp
  have hm (i : ℕ) (hi : i ∈ Finset.range (p.totalDegree+1)) :=
    aux i (part i p) ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hp)
  rw [← decompose p, map_sum]
  refine ⟨(mem_restrictTotalDegree _ _ _).mp (Submodule.sum_mem _ fun i hi ↦ (hm i hi).1), ?_⟩
  rw [map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi ↦ (hm i hi).2)

variable (hs : ∀ u : Coordinate W, ∃ R : Tail ι, ∀ p ∈ S, R.op (creation u) p ∈ S)

include hs

theorem initial_creation (u : Coordinate W) {p : Pol ι} (hp : p ∈ initial S) :
    (MvPolynomial.X (R := ℂ) u) • p ∈ initial S := by
  intro d
  rw [Algebra.smul_def]
  change ∃ q ∈ S, q.totalDegree ≤ d ∧ homogeneousComponent d q =
    homogeneousComponent d (creation u * p)
  rw [creation_part h]
  split
  · rename_i hd
    obtain ⟨q, hq, hm, he⟩ := hp (d-2)
    obtain ⟨R, hR⟩ := hs u
    obtain ⟨ht, hv⟩ := normal_degree h u R q _ hm
    rw [Nat.sub_add_cancel hd] at ht hv
    exact ⟨_, hR _ hq, ht, hv.trans (congrArg _ he)⟩
  exact ⟨0, S.zero_mem, by simp, map_zero _⟩

theorem initial_smul (r : Poly W) {p : Pol ι} (hp : p ∈ initial S) : r • p ∈ initial S := by
  induction r using MvPolynomial.induction_on with
  | C c => rw [h.scalar_smul]; exact (initial S).smul_mem c hp
  | add _ _ ha hb => rw [add_smul]; exact (initial S).add_mem ha hb
  | mul_X r u hr => rw [mul_comm, mul_smul]; exact initial_creation h hs u hr

end BMSZ.Analysis.SectionTen.Moment.Fock
