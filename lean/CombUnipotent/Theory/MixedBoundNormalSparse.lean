import CombUnipotent.Theory.MixedBoundNormalEliminate

/-! # Leading monomials supported on every set of dependent coordinates -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ} (a : Fin r → Coordinate B.V)


theorem sparse {d : ℕ} (s : Fin d ↪ Fin r) (hs : ¬ Dominant B I (a ∘ s)) :
    ∃ m : Fin r →₀ ℕ, eliminable B I a m ∧ ∀ i ∉ Set.range s, m i = 0 := by
  obtain ⟨p,hp,hp'⟩ := dependence B I (a ∘ s) hs
  let q := rename s p
  have hq : q ≠ 0 := fun h ↦ hp ((rename_injective s s.injective) (h.trans (map_zero _).symm))
  have ht : q ∈ equations B I a := by
    rw [equations_iff]
    unfold q
    rw [rename_rename]
    exact (equations_iff B I (a ∘ s) p).mp hp'
  obtain ⟨m,hm,hm'⟩ := q.support.exists_max_image priority (support_nonempty.mpr hq)
  refine ⟨m,⟨q,ht,hm,hm'⟩,?_⟩
  unfold q at hm
  rw [support_rename_of_injective s.injective] at hm
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hm
  exact Finsupp.mapDomain_of_notMem_range x

def Restricted (d : ℕ) : Prop := ∀ s : Fin (d+1) ↪ Fin r, ¬ Dominant B I (a ∘ s)

theorem threshold {d : ℕ} (h : Restricted B I a d) :
    ∃ N : ℕ, ∀ s : Fin (d+1) ↪ Fin r,
      ∃ m : Fin r →₀ ℕ, eliminable B I a m ∧ (∀ i ∉ Set.range s, m i = 0) ∧
        Finsupp.degree m ≤ N := by
  choose m hm hm' using fun s : Fin (d+1) ↪ Fin r ↦ sparse B I a s (h s)
  exact ⟨Finset.univ.sup (fun s ↦ Finsupp.degree (m s)),fun s ↦
    ⟨m s,hm s,hm' s,Finset.le_sup (f := fun t ↦ Finsupp.degree (m t)) (Finset.mem_univ s)⟩⟩

end BMSZ.Theory.MixedBound
