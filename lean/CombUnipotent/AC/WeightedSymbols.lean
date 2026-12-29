import CombUnipotent.AC.WeightedProjection

/-! # Reduction of the actual quotient on a homogeneous tensor -/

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

abbrev imageRead :=
  readout (Z.imageRaising F).layers ((Z.presentation M F.agrees).exhaustive F.good) 0

def rawSymbol : Pol ι ⊗[ℂ] F.levels.Gr →ₗ[ℂ] (Z.imageRaising F).layers.Gr :=
  let E := TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)
  let A := symbols (Z.tensorRaising F.levels).layers
    (Z.tensor_exhaustive F.levels F.good.exhaustive) 0
  let B := symbols (Z.imageRaising F).layers ((Z.presentation M F.agrees).exhaustive F.good) 0
  B.toLinearMap.comp ((Z.weightedProjection F).gr.comp (A.symm.toLinearMap.comp E.toLinearMap))

theorem rawSymbol_reduce (u : (Z.weighted F).rees) :
    Z.rawSymbol F (Z.weightedReduce F u) =
      Z.imageRead F ((Z.weightedProjection F).lift u) := by
  simp only [rawSymbol,LinearMap.comp_apply,LinearEquiv.coe_coe,Z.weighted_read,readTensor,
    readout,LinearEquiv.symm_apply_apply,Arrow.gr_symbol]
  rfl

/-- Exact weight for each parity of the oscillator degree. -/
theorem rawSymbol_pure {j m : ℕ} (p : Slot ι j) (x : F.levels.space m) :
    Z.rawSymbol F (p.val ⊗ₜ[ℂ] F.levels.term m x) =
      (Z.imageRaising F).layers.term (j/2+m) ((Z.imageRaising F).pure p x) := by
  obtain ⟨z,hz,he⟩ := Filtered.Natural.pure (Z.tensorRaising F.levels).layers
    (Z.tensor_exhaustive F.levels F.good.exhaustive) 0 (j/2+m) ((Z.tensorRaising F.levels).pure p x)
  have hu : Z.weightedReduce F z = p.val ⊗ₜ[ℂ] F.levels.term m x := by
    apply (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).injective
    rw [Z.weighted_read,TensorSymbol.equiv_pure]
    exact he
  rw [← hu,Z.rawSymbol_reduce]
  apply readout_term
  intro i
  change (Z.weightedProjection F).base (z.val i) = _
  rw [hz,apply_ite (Z.weightedProjection F).base,map_zero]
  rfl

end Model

end BMSZ.AC
