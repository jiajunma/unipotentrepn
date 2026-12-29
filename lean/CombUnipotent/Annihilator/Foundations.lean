import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.Simple
import CombUnipotent.Annihilator.Coefficients
import CombUnipotent.Annihilator.Translation
import CombUnipotent.Annihilator.Tensor

/-! # The PBW variety in the Lie group realization -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV

def LieData.pbw (D : LieData) : PBW D.L D.U := enveloping D.L

theorem LieData.pbw_gen (D : LieData) (X : D.L) : (D.pbw.gen X).val = D.gen X := rfl


variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {I : Type} {T : Tensors Q} {M : I → Wall.Fibre D.U}

/-- The tensor factors of the Grothendieck action have scalar principal symbol. -/
def Products.finiteTensor (P : Products T M) (f : T.F) (i : I) :
    FiniteTensor D.pbw (M i) (P.obj f i) where
  n := P.n f
  Δ := P.action f
  tensor := P.identify f i
  degree X j k := ⟨_, P.degree f X j k⟩

/-- Every constituent of this tensor product is a PBW translation step. -/
theorem Products.step (P : Products T M) (f : T.F) (i j : I)
    (h : j ∈ P.factors f i) : D.pbw.Step (M i) (M j) :=
  ⟨P.obj f i, ⟨P.finiteTensor f i⟩, (P.series f i).lower j h⟩

end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

/-- Algebraic obligations in the adjoint and PBW arguments. These are scoped
to an actual enveloping algebra. No instance is installed globally. -/
class Enveloping (D : LieData) : Prop where
  quotients : SimpleQuotients D.U
  inner : InnerStability D
  symbols : D.pbw.TensorSymbols

/-- The real input is indexed by the real group and the chosen complex map. -/
class Pair {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    (S : RealSetting F) : Prop where
  primitive : HCPrimitive S

end BMSZ.LocalAssumptions
