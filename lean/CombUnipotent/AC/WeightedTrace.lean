import CombUnipotent.AC.NaturalRaising
import CombUnipotent.AC.TopSymbols
import CombUnipotent.AC.LaurentPresentation

/-! # Trace operators on the Laurent space of the weighted tensor -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial BMSZ.AC.Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

open Filtered Filtered.Natural
variable {M : HC s X} (F : HC.Filtration M)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

namespace Model

abbrev weighted :=
  atOffset (Z.tensorRaising F.levels).layers
    (Z.tensor_exhaustive F.levels F.good.exhaustive) 0

abbrev readTensor :=
  readout (Z.tensorRaising F.levels).layers
    (Z.tensor_exhaustive F.levels F.good.exhaustive) 0

def weightedReduce : (Z.weighted F).rees →ₗ[ℂ] Pol ι ⊗[ℂ] F.levels.Gr :=
  (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).symm.toLinearMap.comp
    (Z.readTensor F)

theorem weighted_read (u : (Z.weighted F).rees) :
    TensorSymbol.equiv F.levels (Z.tensorRaising F.levels) (Z.weightedReduce F u) =
      Z.readTensor F u := LinearEquiv.apply_symm_apply _ _

theorem weighted_onto : Function.Surjective (Z.weightedReduce F) :=
  (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).symm.surjective.comp
    (readout_onto _ _ _)

theorem weighted_ker : (Z.weightedReduce F).ker = (Z.weighted F).shift.range := by
  ext z
  rw [LinearMap.mem_ker,weightedReduce,LinearMap.comp_apply,LinearEquiv.coe_coe,
    map_eq_zero_iff _ (LinearEquiv.injective _)]
  rw [← LinearMap.mem_ker,readTensor,readout_ker]

def weightedTrace (i : δ) : Operator (Z.weighted F) 1 :=
  rising (Z.tensor_exhaustive F.levels F.good.exhaustive) 0
    (Z.tensorSource_shift F.levels (d.linear i))

include hv hs in
theorem weighted_axis (i : δ) :
    (Z.weightedTrace d F i).op = (Z.relative M hv hs).act (d.axes i) :=
  (Z.relative_axis d F hv hs i).symm

theorem weighted_graph (i : δ) (u : (Z.weighted F).rees) :
    Z.weightedReduce F ((Z.weightedTrace d F i).lift u) =
      d.graph F.levels.Gr i (Z.weightedReduce F u) := by
  apply (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).injective
  rw [Z.weighted_read,← Z.relative_symbol d F,Z.weighted_read]
  exact rising_reduce _ _ _ _

end Model

end BMSZ.AC
