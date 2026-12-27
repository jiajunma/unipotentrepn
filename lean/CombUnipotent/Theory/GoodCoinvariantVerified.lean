import CombUnipotent.Theory.GoodCoinvariantScoped

/-! # Extending the scope by towers constructed from registered pairs -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower

/-- Add the concrete models for the actual registered smooth categories
and dual pairs. All other scopes remain as they were. -/
def verified (D : LocalData) : LocalData := {D with
  towers := {T | T ∈ D.towers ∨ ∃ (M : Models) (k : M.Stable), M.Registered D ∧ T = M.tower k} }

variable {D : LocalData}

instance verifiedAssumptions [a : LocalAssumptions D] : LocalAssumptions (verified D) where
  __ := a
  howeCW T h := by
    rcases h with h | ⟨M,k,_,rfl⟩
    · exact a.howeCW T h
    · exact M.howeCW k
  howeDuality T h := by
    rcases h with h | ⟨M,k,r,rfl⟩
    · exact a.howeDuality T h
    · exact r.duality k
  howeMultiplicity T h := by
    rcases h with h | ⟨M,k,r,rfl⟩
    · exact a.howeMultiplicity T h
    · exact r.multiplicity k
  finiteLength T h := by
    rcases h with h | ⟨M,k,r,rfl⟩
    · exact a.finiteLength T h
    · exact r.finite

theorem Models.Registered.tower {M : Models} (r : M.Registered D) (k : M.Stable) :
    M.tower k ∈ (verified D).towers :=
  Or.inr ⟨M,k,r,rfl⟩

end BMSZ.Theory.GoodCoinvariant
