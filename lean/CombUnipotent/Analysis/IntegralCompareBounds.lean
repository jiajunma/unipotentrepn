import CombUnipotent.Analysis.IntegralGoodTerm
import CombUnipotent.Analysis.IntegralCompareExhaust

/-! # Opposite ends of the two comparison filtrations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}

theorem single_section (n : ℕ) (x : X) (hx : x ∈ F.space n) :
    ∃ z : F.sections, z.val n = x := by
  refine ⟨F.pureSection n ⟨x,hx⟩,?_⟩
  change (if n = n then x else 0) = x
  simp

variable {ha : F.act = G.act} {k : ℤ} (h : F.compare G ha k = ⊤)
include h

theorem compare_nat (n : ℕ) : F.space n ≤ G.level ((n:ℤ)+k) := by
  induction n with
  | zero =>
    rw [F.start]
    exact bot_le
  | succ n ih =>
    intro x hx
    obtain ⟨z,rfl⟩ := single_section _ x hx
    have hm : F.lower.mkQ z ∈ F.compare G ha k := h.ge (by trivial)
    obtain ⟨u,hu,hfit⟩ := related_some.mp ((mem_compare ha).mp hm)
    have he : z-u ∈ F.lower := (Submodule.Quotient.eq _).mp hu.symm
    have hs := hfit (n+1 : ℕ)
    rw [readZ_nat] at hs
    have hl : z.val (n+1) - u.val (n+1) ∈ G.level (((n+1:ℕ):ℤ)+k) :=
      G.level_mono (by omega : (n:ℤ)+k ≤ ((n+1:ℕ):ℤ)+k) (ih (he n))
    simpa only [sub_add_cancel] using (Submodule.add_mem _ hl hs)

theorem compare_level (j : ℤ) : F.level j ≤ G.level (j+k) := by
  rcases le_or_gt j 0 with hj|hj
  · rw [F.level_zero hj]
    exact bot_le
  have hn := compare_nat h j.toNat
  rw [Int.toNat_of_nonneg hj.le] at hn
  exact hn

theorem compare_bottom : G.compare F ha.symm (-k-1) = ⊥ := by
  refine bot_unique (fun x hx ↦ ?_)
  obtain ⟨z,rfl,hz⟩ := related_some.mp ((mem_compare ha.symm).mp hx)
  refine (Submodule.Quotient.mk_eq_zero _).mpr ((lower_iff z).mpr (fun j ↦ ?_))
  simpa only [show j+(-k-1)+k = j-1 by omega] using compare_level h _ (hz j)

end BMSZ.Analysis.SectionTen.Moment.Layers
