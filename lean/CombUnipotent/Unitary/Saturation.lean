import CombUnipotent.Unitary.Inequalities
import CombUnipotent.Orbit.LeviMerge

/-! # At each interleaving point the rank forces both inertia bounds to be sharp -/

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Finset

variable {k : ℕ} {E F G : SYD} {a b c : Signs} {bs : DualPart}

namespace Bound
variable (h : Bound bs E F) (hb : bs.SortedGE) (hf : F.cols = glRaw E.cols bs)
include h hb hf

theorem equality {i j : ℕ} (hl : Levi.cut E.cols bs i ≤ j) (hr : j ≤ Levi.cut E.cols bs (i+1)) :
    powers F (2*i+j) = addPair (powers E j) (ranks bs i) := by
  have he := powers_total F (2*i+j)
  rw [hf,Levi.merge_rank E.sorted hb hl hr,← powers_total E] at he
  obtain ⟨h₁,h₂⟩ := h i j
  dsimp only [addPair] at h₁ h₂
  apply Prod.ext <;> dsimp only [addPair] <;> omega

theorem unique (hg : G.cols = E.cols) (h' : Bound bs G F) : G = E := by
  refine powers_ext hg fun j ↦ ?_
  obtain ⟨i,hl,hr⟩ := Levi.cut_exists E.cols bs j
  have he := h.equality hb hf hl hr
  rw [← hg] at hl hr hf
  have hk := h'.equality hb hf hl hr
  rw [he] at hk
  simp only [addPair,Prod.mk.injEq,add_left_inj] at hk
  exact (Prod.ext hk.1 hk.2).symm

theorem mem : F ∈ support E bs := by
  obtain ⟨hs,hc⟩ := inverse E.sorted hf
  rwa [h.unique hb hf hc (support_bound hs)] at hs

end Bound

theorem signed_support_iff (hb : bs.SortedGE) :
    F ∈ support E bs ↔ F.cols = glRaw E.cols bs ∧ Bound bs E F :=
  ⟨fun h ↦ ⟨support_columns h,support_bound h⟩,fun ⟨hf,h⟩ ↦ h.mem hb hf⟩

end BMSZ.TypeA.Induction
