import CombUnipotent.Theory.MixedBoundNormalGenerate

/-!
# Leading terms of relations on a finite list of variables

This adapts MixedBoundNormalSparse to an arbitrary ideal of relations.
The projection test takes place entirely in a commutative polynomial ring.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.NormalImages
open Module MvPolynomial BMSZ.Theory.MixedBound
open scoped Classical

variable {r d N n : ℕ} (J : Ideal (MvPolynomial (Fin r) ℂ))

def Restricted (d : ℕ) : Prop :=
  ∀ s : Fin (d+1) ↪ Fin r, ∃ p : MvPolynomial (Fin (d+1)) ℂ, p ≠ 0 ∧
    ∀ z ∈ zeroLocus ℂ J, eval (z ∘ s) p = 0

def Leading (m : Fin r →₀ ℕ) : Prop :=
  ∃ p ∈ J, m ∈ p.support ∧ ∀ y ∈ p.support, priority y ≤ priority m

theorem sparse (h : Restricted J d) (s : Fin (d+1) ↪ Fin r) :
    ∃ m : Fin r →₀ ℕ, Leading J m ∧ ∀ i ∉ Set.range s, m i = 0 := by
  obtain ⟨p,hp,hz⟩ := h s
  have hr : rename s p ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply mem_vanishingIdeal_iff.mpr
    intro z he
    rw [aeval_eq_eval,eval_rename]
    exact hz z he
  obtain ⟨k,hk⟩ := hr
  let q := rename s (p^k)
  have hq : q ≠ 0 := fun e ↦ pow_ne_zero k hp
    (rename_injective s s.injective (e.trans (map_zero _).symm))
  have ht : q ∈ J := by rwa [show q = (rename s p)^k from map_pow _ _ _]
  obtain ⟨m,hm,hm'⟩ := q.support.exists_max_image priority (support_nonempty.mpr hq)
  refine ⟨m,⟨q,ht,hm,hm'⟩,?_⟩
  unfold q at hm
  rw [support_rename_of_injective s.injective] at hm
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hm
  exact Finsupp.mapDomain_of_notMem_range x

theorem threshold (h : Restricted J d) :
    ∃ N : ℕ, ∀ s : Fin (d+1) ↪ Fin r,
      ∃ m : Fin r →₀ ℕ, Leading J m ∧ (∀ i ∉ Set.range s, m i = 0) ∧
        Finsupp.degree m ≤ N := by
  choose m hm hm' using sparse J h
  exact ⟨Finset.univ.sup (fun s ↦ Finsupp.degree (m s)),fun s ↦
    ⟨m s,hm s,hm' s,Finset.le_sup (f := fun t ↦ Finsupp.degree (m t)) (Finset.mem_univ s)⟩⟩

end BMSZ.Counting.Continuation.AV.NormalImages
