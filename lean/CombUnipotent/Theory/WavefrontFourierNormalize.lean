import CombUnipotent.Theory.WavefrontFourierTransverse

/-! # The real Haar measure determined by both slice measures -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (hp : Isotropic C P)

def transversal :
    (realRadical C P × realBlocks hp × realRadical C P) ≃L[ℝ] realLie C :=
  ((ContinuousLinearEquiv.prodComm ℝ (realRadical C P) (realBlocks hp × realRadical C P)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (realBlocks hp) (realRadical C P) (realRadical C P))).trans
      (wittEquiv hp)

theorem transversal_eval (z : realRadical C P) (x : realBlocks hp) (r : realRadical C P) :
    (transversal hp (z,x,r)).val = x.val + r.val + cartanOnChart C z.val := rfl

theorem transversal_zero (x : realBlocks hp) (r : realRadical C P) :
    (transversal hp (0,x,r)).val = x.val + r.val := by
  rw [transversal_eval,show (0 : realRadical C P).val = 0 from rfl,map_zero,add_zero]

theorem transversal_phase (p : realRadical C P × realBlocks hp × realRadical C P)
    (x : realBlocks hp) (y : realRadical C P) :
    pairing (transversal hp p).val (x.val + y.val) =
      leviPhase hp p.2.1 x + radicalPhase C P p.1 y :=
  witt_phase hp (p.2.1,p.2.2,p.1) x y

variable (η : Measure (realBlocks hp)) [η.IsAddHaarMeasure]
    (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure]
    (U : realRadical C P ≃L[ℝ] realRadical C P)

def normalizedHaar : Measure (realLie C) :=
  (transverseMeasure (η.prod ν) ν U).map (transversal hp)

instance : (normalizedHaar hp η ν U).IsAddHaarMeasure := by
  let : (η.prod ν).IsAddHaarMeasure := by infer_instance
  let : (transverseMeasure (η.prod ν) ν U).IsAddHaarMeasure := by infer_instance
  exact (transversal hp).isAddHaarMeasure_map _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
