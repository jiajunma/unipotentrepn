import CombUnipotent.Analysis.QuaternionFourANHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Modular factors from the real dimensions of the root groups -/

noncomputable section
namespace BMSZ.Analysis.Positive.RootChart
open MeasureTheory MeasureTheory.Measure Real Module
open scoped ENNReal

theorem prod_map {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]
    [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    {f : X → X} {g : Y → Y} {a b : ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf' : Measure.map f volume = ENNReal.ofReal (exp a) • volume)
    (hg' : Measure.map g volume = ENNReal.ofReal (exp b) • volume) :
    Measure.map (Prod.map f g) volume = ENNReal.ofReal (exp (a+b)) • volume := by
  change Measure.map (Prod.map f g) (volume.prod volume) = _ • (volume.prod volume)
  rw [← Measure.map_prod_map _ _ hf hg,hf',hg',Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,exp_add,ENNReal.ofReal_mul (exp_pos _).le]

theorem exp_map (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]
    (t : ℝ) : Measure.map (exp (-t) • ·) (volume : Measure X) =
      ENNReal.ofReal (exp (finrank ℝ X * t)) • volume := by
  rw [map_addHaar_smul _ (exp_pos _).ne',exp_neg,inv_pow,inv_inv,
    abs_of_pos (by positivity : 0 < (exp t) ^ finrank ℝ X),exp_natCast_mul]

theorem id_map (X : Type*) [MeasureSpace X] : Measure.map id (volume : Measure X) =
    ENNReal.ofReal (exp 0) • volume := by rw [Measure.map_id,exp_zero,ENNReal.ofReal_one,one_smul]

theorem conjugate_square {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] {n b : B} (hc : b * n = n * n * b) :
    modularCharacter n = 1 := by
  have h := congrArg modularCharacter hc
  rw [map_mul,map_mul,map_mul,mul_comm _ (modularCharacter b)] at h
  have hp : 0 < modularCharacter b := modularCharacterFun_pos _
  have hq : 0 < modularCharacter n := modularCharacterFun_pos _
  have he := mul_left_cancel₀ hp.ne' h
  exact (mul_left_cancel₀ hq.ne' (he.symm.trans (mul_one _).symm))

end BMSZ.Analysis.Positive.RootChart
