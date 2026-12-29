import CombUnipotent.Analysis.OpenCellCompactTenInstances
import CombUnipotent.Analysis.NativeFirst
import CombUnipotent.Analysis.IntegralFockFrameCriterion
import CombUnipotent.Analysis.IntegralFockDoublePair
import CombUnipotent.Theory.Continuous

/-! # Normalized oscillators and their transported actions before choosing packet charts -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Heisenberg Analysis.Symplectic

attribute [local instance] ClassicalGroup.locally
variable {S A : ClassicalGroup}

/-- Normalization on both compact subgroups, before any painting or row is fixed. -/
structure Standard (S A : ClassicalGroup) where
  l : ℕ
  Ω : Oscillator (S.G × A.G) l
  pair : DualPair S.native.defining A.native.defining Ω
  cover : S.CoverData
  source : A.CoverData
  normalized : Two.Normalized Ω cover.standard.line source.standard.line

variable {G H : Type} [Group G] [Group H]
  (i : S.G ≃* G) (j : A.G ≃* H)

def action (P : Standard S A) : Action (G × H) where
  V := Model P.l
  act := {
    toFun := fun g ↦ (P.Ω.atPoint (i.symm g.1,j.symm g.2)).op.toLinearEquiv.toLinearMap
    map_one' := LinearMap.ext fun x ↦ by
      change (P.Ω.atPoint (i.symm 1,j.symm 1)).op x = x
      rw [map_one,map_one]
      exact P.Ω.one x
    map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
      change (P.Ω.atPoint (i.symm (g.1*h.1),j.symm (g.2*h.2))).op x = _
      rw [map_mul,map_mul]
      exact P.Ω.mul (i.symm g.1,j.symm g.2) (i.symm h.1,j.symm h.2) x }
  cont g := (P.Ω.atPoint (i.symm g.1,j.symm g.2)).op.continuous

end BMSZ.Theory.GoodIntegral.OscillatorChoice
