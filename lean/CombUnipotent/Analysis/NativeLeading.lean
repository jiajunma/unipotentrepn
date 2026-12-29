import CombUnipotent.Analysis.IntegralFockWeyl

/-!
# Initial spaces for the degree filtration of the polynomial oscillator

Take all highest homogeneous terms of a linear subspace. Inclusion of
initial spaces detects equality on nested subspaces, without a degree
bound on the generators. The filtration starts in degree zero.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open MvPolynomial
open scoped Classical

variable {ι : Type} {S T : Submodule ℂ (Pol ι)}

def initial (S : Submodule ℂ (Pol ι)) : Submodule ℂ (Pol ι) where
  carrier := {p | ∀ d : ℕ, ∃ q ∈ S, q.totalDegree ≤ d ∧ homogeneousComponent d q =
    homogeneousComponent d p}
  zero_mem' d := ⟨0, S.zero_mem, by simp, rfl⟩
  add_mem' := by
    intro p r hp hr d
    obtain ⟨q, hq, hd, he⟩ := hp d
    obtain ⟨s, hs, ht, hf⟩ := hr d
    exact ⟨q+s, S.add_mem hq hs, (mem_restrictTotalDegree _ _ _).mp
      ((restrictTotalDegree ι ℂ d).add_mem ((mem_restrictTotalDegree _ _ _).mpr hd)
        ((mem_restrictTotalDegree _ _ _).mpr ht)), by rw [map_add, he, hf, map_add]⟩
  smul_mem' := by
    intro c p hp d
    obtain ⟨q, hq, hd, he⟩ := hp d
    exact ⟨c • q, S.smul_mem _ hq, (mem_restrictTotalDegree _ _ _).mp
      ((restrictTotalDegree ι ℂ d).smul_mem c ((mem_restrictTotalDegree _ _ _).mpr hd)),
      by rw [map_smul, he, map_smul]⟩

theorem initial_mono (h : S ≤ T) : initial S ≤ initial T := by
  intro p hp d
  obtain ⟨q, hq, hd, he⟩ := hp d
  exact ⟨q, h hq, hd, he⟩

theorem top_mem_initial {p : Pol ι} (hp : p ∈ S) (d : ℕ) (hd : p.totalDegree ≤ d) :
    homogeneousComponent d p ∈ initial S := by
  intro i
  rw [homogeneousComponent_of_mem (homogeneousComponent_mem d p)]
  split
  · rename_i h
    subst i
    exact ⟨p, hp, hd, rfl⟩
  exact ⟨0, S.zero_mem, by simp, map_zero _⟩

theorem initial_le_of_graded
    (h : ∀ d, ∀ p ∈ S, homogeneousComponent d p ∈ S) : initial S ≤ S := by
  intro p hp
  rw [← decompose p]
  refine S.sum_mem fun d _ ↦ ?_
  obtain ⟨q, hq, _, he⟩ := hp d
  change homogeneousComponent d p ∈ S
  rw [← he]
  exact h d _ hq

theorem initial_reflect (h : S ≤ T) (he : initial T ≤ initial S) : T ≤ S := by
  have step (d : ℕ) (p : Pol ι) (hp : p ∈ T) (hd : p.totalDegree ≤ d) : p ∈ S := by
    induction d generalizing p with
    | zero =>
      obtain ⟨q, hq, hdq, ht⟩ := he (top_mem_initial hp 0 hd) 0
      rw [homogeneousComponent_of_mem (homogeneousComponent_mem 0 p), ite_eq_left rfl] at ht
      have h₀ (r : Pol ι) (hr : r.totalDegree ≤ 0) : homogeneousComponent 0 r = r := by
        simpa only [Nat.eq_zero_of_le_zero hr, zero_add, Finset.range_one, Finset.sum_singleton]
          using sum_homogeneousComponent r
      rw [h₀ q hdq, h₀ p hd] at ht
      exact ht ▸ hq
    | succ d ih =>
      obtain ⟨q, hq, hdq, ht⟩ := he (top_mem_initial hp (d+1) hd) (d+1)
      rw [homogeneousComponent_of_mem (homogeneousComponent_mem (d+1) p), ite_eq_left rfl] at ht
      have hh : (p-q).totalDegree ≤ d+1 := (mem_restrictTotalDegree _ _ _).mp
        ((restrictTotalDegree ι ℂ (d+1)).sub_mem ((mem_restrictTotalDegree _ _ _).mpr hd)
          ((mem_restrictTotalDegree _ _ _).mpr hdq))
      have hx : homogeneousComponent (d+1) (p-q) = 0 := by rw [map_sub, ht, sub_self]
      have heq : ∑ i ∈ Finset.range (d+1), homogeneousComponent i (p-q) = p-q := by
        by_cases hd' : (p-q).totalDegree = d+1
        · have he' := sum_homogeneousComponent (p-q)
          rwa [hd', Finset.sum_range_succ, hx, add_zero] at he'
        rw [← sum_homogeneousComponent (p-q)]
        conv_lhs => rw [sum_homogeneousComponent]
        exact Finset.sum_subset (Finset.range_mono (by omega)) (fun i _ hi ↦
          homogeneousComponent_eq_zero i _ (by rw [Finset.mem_range] at hi; omega)) |>.symm
      have hsmall : (p-q).totalDegree ≤ d := by
        apply (mem_restrictTotalDegree _ _ _).mp
        rw [← heq]
        exact (restrictTotalDegree ι ℂ d).sum_mem fun i hi ↦
          (mem_restrictTotalDegree _ _ _).mpr ((slot_degree (part i (p-q))).trans
            (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      have hnew := S.add_mem (ih _ (T.sub_mem hp (h hq)) hsmall) hq
      rwa [sub_add_cancel] at hnew
  exact fun p hp ↦ step _ p hp le_rfl

end BMSZ.Analysis.SectionTen.Moment.Fock
