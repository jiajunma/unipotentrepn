import CombUnipotent.AC.WeightedTarget
import CombUnipotent.AC.WeightedPresentation

/-! # A separate lift for each target polynomial and the actual clearing condition -/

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

theorem target_scalar (v : Coordinate W) (u : Pol ι ⊗[ℂ] F.levels.Gr) :
    let E := TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)
    (Z.tensorRaising F.levels).layers.symbol v (E u) =
      E (algebraMap (Poly W) (Pol ι) (MvPolynomial.X v) • u) := by
  dsimp only
  induction u using TensorProduct.inductionOn with
  | tmul p x =>
    rw [TensorProduct.smul_tmul']
    have h := Z.tensorTarget_symbol F.levels v p x
    dsimp only at h
    rw [Algebra.smul_def] at h
    exact h
  | add _ _ h k => rw [map_add,map_add,h,k,smul_add,map_add]

theorem target_reduce (v : Coordinate W) (z : (Z.weighted F).rees) :
    Z.weightedReduce F ((Z.weightedTarget F v).lift z) =
      algebraMap (Poly W) (Pol ι) (MvPolynomial.X v) • Z.weightedReduce F z := by
  apply (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).injective
  rw [Z.weighted_read,← Z.target_scalar F,Z.weighted_read]
  exact act_reduce _ _ _ _

/-- The target denominator need not admit an operator calculus in
commuting variables on the ungraded representation. -/
theorem target_lift (q : Poly W) :
    ∃ T, Relative.Lift (U := ↥(Z.weighted F).rees) (fun g ↦ (Z.weightedCompact F hv hs g).lift)
      (Z.weighted F).shift (Z.weightedReduce F) (fun i ↦ (Z.weightedTrace d F i).lift)
      T ((algebraMap (Poly W) (Pol ι) q) • 1) := by
  let := moment_tower (of_pullback β α Z.tgt)
  refine Relative.lift_polynomial (V := Pol ι ⊗[ℂ] F.levels.Gr) (U := ↥(Z.weighted F).rees)
    (IsScalarTower.toAlgHom ℂ (Poly W) (Pol ι)) ?_ q
  intro v
  exact ⟨_,Relative.lift_filtered _ _ _ (Z.weightedTarget F v) _
    (Z.target_compact F hv hs v) (Z.target_trace d F v) (Z.target_reduce F v)⟩

include Z in
theorem target_clears {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
    (h : DualPart.RegularDescent xs (finrank ℂ V))
    (he : finrank ℂ V - xs.tail.sum ≤ 1)
    (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
    (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V))) :
    Relative.Clears (d.graph (ι := ι) F.levels.Gr) ((algebraMap (Poly W) (Pol ι) q) • 1) :=
  Relative.clears_scalar (Z.top_graph_symbols d F h he hx hq hb)

end Model

end BMSZ.AC
