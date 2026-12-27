import CombUnipotent.Analysis.IntegralFockDoubleLift

/-! # Standard native oscillators with prescribed signatures and line data -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Heisenberg RootDensity Symplectic Symplectic.Two Positive.ClassicalRoots

variable {A U : ClassicalGroup} (a : A.CoverData) (u : U.CoverData)

theorem CoverData.oscillator (h : Fock.Matching A.sig U.sig) :
    ∃ (l : ℕ) (P : Oscillator (A.G × U.G) l),
      Nonempty (DualPair A.native.defining U.native.defining P) ∧
        Normalized P a.standard.line u.standard.line := by
  have : LocallyCompactSpace A.G := A.native.localG
  have : LocallyCompactSpace U.G := U.native.localG
  exact Native.Extension.normalized_oscillator (X := A.native) (Y := U.native)
    a.finite u.finite _ _ h

theorem standard_pair (s t : Signature) (h : Fock.Matching s t) :
    ∃ (A U : ClassicalGroup) (a : A.CoverData) (u : U.CoverData)
      (l : ℕ) (P : Oscillator (A.G × U.G) l),
      A.sig = s ∧ U.sig = t ∧ Nonempty (DualPair A.native.defining U.native.defining P) ∧
        Normalized P a.standard.line u.standard.line := by
  obtain ⟨A,rfl,a,_⟩ := standard_exists s
  obtain ⟨U,rfl,u,_⟩ := standard_exists t
  obtain ⟨l,P,hP,hN⟩ := a.oscillator u h
  exact ⟨A,U,a,u,l,P,rfl,rfl,hP,hN⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
