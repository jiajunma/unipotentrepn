import CombUnipotent.Fock.Survival

/-! # Common hypotheses on completions and smooth duals in the unitary tower -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

open BMSZ.TypeA
namespace System
variable {M : System}

/-- Require the full completed tensor model only on adjacent groups of
a valid tower. No nonvanishing or irreducibility is assumed. -/
def Completions (M : System) : Prop :=
  ∀ (t : PUP), t.shape.colLens ≠ [] → ∀ x, M.Projective t.group t.descend.group x

def Separates (M : System) : Prop :=
  ∀ g x, Nonempty (DualPair (M.rep g x) (M.rep g (M.dual g x)))

theorem Completions.printed (h : M.Completions) : M.Printed :=
  fun t ht ↦ (h t ht _).full

theorem Completions.three (h : M.Completions) (hd : M.Separates) : M.ProjectiveSteps := by
  have he : painting.shape.colLens = [1,1,1] := columns
  have hn (t : PUP) : t.descend.shape.colLens = t.shape.colLens.tail :=
    shift_cols t.shape
  have h₁ := h painting.descend.descend (by simp [hn,he])
  have h₂ := h painting.descend (by simp [hn,he])
  have h₃ := h painting (by simp [he])
  obtain ⟨hu,hm,hc,hz⟩ := four_groups
  rw [hc,hz] at h₁
  rw [hm,hc] at h₂
  rw [hu,hm] at h₃
  exact ⟨h₁ _,h₂ _,h₃ _,hd _ _,hd _ _⟩

theorem test_both (h : M.Completions) (hd : M.Separates) (hf : M.StandardFock)
    (hs : M.StandardSum) : Subsingleton (M.rep painting.group (M.run false painting)).V ∧
      Nontrivial (M.rep painting.group (M.run true painting)).V ∧
      M.run true painting ≠ M.run false painting := by
  refine ⟨?_,M.corrected_survives (h.three hd) hs,M.distinct_runs (h.three hd) hs h.printed hf⟩
  rw [groups.1]
  exact M.printed_zero h.printed hf

end System

end BMSZ.UnitaryFock
