import CombUnipotent.Theory.SplitVogan
import CombUnipotent.Theory.FineFamily

/-! # Subquotients and compact types along an arbitrary finite filtration -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open FineExterior (Family Hom)
variable {G I : Type} [Group G] {A : CharacterSpace G} {X : Action G}
    {π : I → Action G} {w : I →₀ ℕ} {i : I}

private theorem support {k : I} (hne : i ≠ k)
    (hi : i ∈ (w + Finsupp.single k 1).support) : i ∈ w.support := by
  simpa only [Finsupp.mem_support_iff,add_apply,
    Finsupp.single_eq_of_ne hne,add_zero] using hi

theorem subquotient (hf : A.Filtration π X w) (hi : i ∈ w.support) :
    Subquotient (π i) X := by
  induction hf with
  | zero => simp at hi
  | @step U V m k _ _ _ seq ih =>
    by_cases hik : i = k
    · subst i
      exact ⟨V,ContinuousLinearMap.id ℂ _,fun _ _ ↦ rfl,Topology.IsClosedEmbedding.id,
        seq.q,seq.proj,seq.onto,seq.openMap⟩
    obtain ⟨Y,f,hf,hc,hq⟩ := ih (support hik hi)
    refine ⟨Y,seq.i.comp f,?_,seq.closed.comp hc,hq⟩
    intro g y
    simp only [ContinuousLinearMap.comp_apply,hf g,seq.inc g]

variable (r : Family A)

/-- Use the specific compact type, even when several fine types are tested. -/
theorem rank_le (j : r.J) (hf : A.Filtration π X w) (hi : i ∈ w.support)
    (hx : r.Admissible X) :
    Module.finrank ℂ (Hom r.incl (r.R j) (π i)) ≤
      Module.finrank ℂ (Hom r.incl (r.R j) X) := by
  induction hf with
  | zero => simp at hi
  | @step U V m k _ hm hk seq ih =>
    let := r.fd j
    let := hx j
    rw [FineExterior.rank_add r.dk seq (r.reg _ hm) (r.reg _ hk).poly (r.strong j)]
    by_cases hik : i = k
    · subst i
      exact Nat.le_add_left _ _
    exact le_trans (ih (support hik hi) (r.submodule seq hx)) (Nat.le_add_right _ _)

theorem positive (h : 0 < r.degree X) :
    ∃ j, 0 < Module.finrank ℂ (Hom r.incl (r.R j) X) := by
  unfold FineExterior.Family.degree FineExterior.mass at h
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨j,Nat.pos_of_ne_zero hj⟩

end BMSZ.Theory.FineVogan
