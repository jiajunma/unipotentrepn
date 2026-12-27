import CombUnipotent.Theory.GoodFibrePoint

/-! # The fibre and its stabilizer character over zero -/

noncomputable section

namespace BMSZ.Theory.GoodFibre
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : Stage} {Y : Smooth S} (u : InductionStep.Line Y)

theorem multiple_zero (V X : Type) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] :
    multiple (layers V X).Gr (Moment.point (0 : Module.End ℂ V)).asIdeal = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.smul_le.mpr
  intro p hp z _
  have e : Moment.ev 0 p = 0 := RingHom.mem_ker.mp hp
  rw [GoodOrigin.scalar,e,zero_smul]
  exact Submodule.zero_mem _

attribute [local instance] GoodOrigin.tower

def line : PolarOrbit.Line (compatible S.toClassicalGroup Y.E) 0
    (SquareRoot.root S.space S.sig.kind) where
  trivialization := ((Submodule.quotEquivOfEqBot _ (multiple_zero S.V Y.E)).restrictScalars ℂ).trans
    ((identification S.V Y.E).trans u.coord.toLinearEquiv)
  scalar g h z := by
    let Q := multiple (layers S.V Y.E).Gr (Moment.point (0 : Module.End ℂ S.V)).asIdeal
    obtain ⟨x,rfl⟩ := Q.mkQ_surjective z
    exact map_smul (Q.mkQ.restrictScalars ℂ) (SquareRoot.root S.space S.sig.kind g) x

def reading (S : Stage) : PolarOrbit.Reading (shared S.toClassicalGroup) 0 (unsigned S)
    (SquareRoot.root S.space S.sig.kind) (SquareRoot.root S.space S.sig.kind) where
  support := ∅
  power _ _ := 0
  zero _ _ _ := rfl
  formula _ _ := by simp
  marked n a _ _ := by
    unfold unsigned
    split
    · split <;> cases n <;> simp [PolarOrbit.cell,signBit,markedRows] <;> split <;> norm_num
    · simp [PolarOrbit.cell,signBit,markedRows]

end BMSZ.Theory.GoodFibre
