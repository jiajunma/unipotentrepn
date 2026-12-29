import CombUnipotent.Annihilator.Blocks
import CombUnipotent.Annihilator.HarishPrimitive
import CombUnipotent.Annihilator.Coefficients
import CombUnipotent.Annihilator.Translation
import CombUnipotent.Annihilator.TensorProof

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

/-- The action on simple classes respects every annihilator variety cutoff. -/
theorem Products.av_factor (P : Products T M) (f : T.F) (i j : I)
    (h : j ∈ P.factors f i) : D.pbw.av (M j) ⊆ D.pbw.av (M i) :=
  (P.step f i j h).subset D.pbw.tensorBound

end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

theorem Enveloping.symbols (D : LieData) : D.pbw.TensorSymbols := D.pbw.tensorSymbols

theorem Enveloping.quotients (D : LieData) : SimpleQuotients D.U :=
  simpleQuotients D.U

theorem Enveloping.inner (D : LieData) : InnerStability D :=
  D.innerStability

theorem Pair.primitive {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    (S : RealSetting F) : HCPrimitive S := hcPrimitive S

end BMSZ.LocalAssumptions
