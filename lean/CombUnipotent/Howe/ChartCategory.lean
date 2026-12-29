import CombUnipotent.Howe.RealCatalog
import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Analysis.NativeTwistDual
import CombUnipotent.Theory.GoodOscillatorWeakCategory

/-!
# Scalar orbit tests, characters and twists in the real catalog

The weak tests needed to compare the two models of the infinitesimal
action follow from the actual smooth category in each chart.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice
open Analysis Analysis.Symplectic Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open GoodTower GoodCoinvariant GoodParameter GoodOscillator InducedUnitary

variable {D : LocalData} {M : Models} (b : Catalog D M)
  {s : Kind} {z : Orbit.Signs} (v : Parameter.Valid s z)

theorem chart_twist (χ : UnitaryCharacter (b s z v).base.G) (X : Action (M.G s z)) :
    operators (Langlands.pull (b s z v).chart.toMonoidHom
      (GoodTower.twist (χ.val.comp (b s z v).chart.symm.toMonoidHom) X)) =
    χ.twist (operators (Langlands.pull (b s z v).chart.toMonoidHom X)) := by
  ext g x
  change χ.val ((b s z v).chart.symm ((b s z v).chart g)) • X.act ((b s z v).chart g) x =
    χ.val g • X.act ((b s z v).chart g) x
  rw [MulEquiv.symm_apply_apply]

theorem real_weak (a : SmoothAtlas b) (s z) (v : Parameter.Valid s z) :
    WeakCategory (b s z v) := by
  let f := b s z v
  have cw := a s z v
  refine ⟨fun X hx ↦ ((cw X).mp hx).poly, fun X hx ↦ ((cw X).mp hx).count,
    fun X hx ↦ ((cw X).mp hx).complete, fun X hx ↦ ((cw X).mp hx).strong,?_,?_,?_⟩
  · intro X hx p hp x L
    exact (((cw X).mp hx).smooth p hp x L).of_le (by simp)
  · intro χ
    apply (cw _).mpr
    change CasselmanWallach f.cover
      (operators (Langlands.pull f.chart.toMonoidHom
        (GoodTower.twist (χ.val.comp f.chart.symm.toMonoidHom) (GoodUnitary.trivialLine _))))
    rw [chart_twist b v]
    exact (scalar_cw f.cover).twist χ
  intro χ _ X hx
  apply (cw _).mpr
  rw [chart_twist b v]
  exact ((cw X).mp hx).twist χ

end BMSZ.Theory.GoodIntegral.OscillatorChoice
