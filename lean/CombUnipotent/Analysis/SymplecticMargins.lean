import CombUnipotent.Analysis.SymplecticIterations
import CombUnipotent.Analysis.ActualMarginsResidual

/-! # The admissible signatures and corrected range used for the two lifts -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity


open ActualMargins
namespace Two.Margins

variable {S T U R : Signature} {κ : ℕ} {μ : ℝ}

theorem iff (hs : T.kind = S.kind.dual) (ht : U.kind = S.kind.dual)
    (hd : 0 < first S T μ) (he : 0 < second S T U) :
    Margins S T U μ ↔
      ((S.kind = .Cstar ∨ S.kind = .Dstar) → second S T U = 2 → 2 < first S T μ) := by
  have e := ActualMargins.proposition_7_4 S T U hs ht hd he
  constructor
  · intro h hS he'
    exact lt_of_not_ge fun h₁ ↦ e.mpr ⟨hS,he',h₁⟩ h.joint
  · intro h
    refine ⟨hs,ht,hd,he,?_⟩
    by_contra hn
    obtain ⟨h₁,h₂,h₃⟩ := e.mp hn
    exact h₃.not_gt (h h₁ h₂)

theorem of_split (h : Split S T U κ) (hμ : -(κ:ℝ)-1 < μ) :
    Margins S T U μ := by
  obtain ⟨hd,he,hs,_⟩ := h.theorem_7_12 hμ
  exact ⟨h.src,h.tgt,hd,he,hs⟩

theorem smaller (h : Split S T U κ) (hμ : -(κ:ℝ)-1 < μ) (hs : S.kind = .Cstar)
    (hr : R.kind = .Cstar) (hd : R.dim + 2 = S.dim) :
    Margins R T U μ ∧ R.kind.nu R.dim + R.kind.extra - U.dim < corrected R T μ := by
  obtain ⟨_,he,h₁,h₂,h₃⟩ := h.smaller hs R hr hd hμ
  exact ⟨⟨by rw [hr,← hs,h.src],by rw [hr,← hs,h.tgt],h₁,by rw [he]; norm_num,h₂⟩,h₃⟩

end Two.Margins
end BMSZ.Analysis.Symplectic
