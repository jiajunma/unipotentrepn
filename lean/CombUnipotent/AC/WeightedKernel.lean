import CombUnipotent.AC.WeightedSymbols
import CombUnipotent.AC.WeightedRelations
import CombUnipotent.AC.TargetLift

/-! # Clearing each kernel vector on the symbols of the weighted tensor -/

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

theorem weighted_symbol_kernel :
    (Z.rawSymbol F).ker = (Rees.saturation (M := ↥(Z.weighted F).rees) (Z.weighted F).shift
      (Relative.upstairs (Z.weightedCompact F hv hs) (Z.weightedTrace d F))).map
        (Z.weightedReduce F) :=
  Relative.transported_kernel _ _ _ (Z.weighted_image F) (Z.weighted_kernel d F hv hs)
    (Z.weighted_presentation d F hv hs) (readout_ker _ _ _) (Z.rawSymbol_reduce F)

include d hv hs in
theorem raw_kernel_power {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
    (h : DualPart.RegularDescent xs (finrank ℂ V))
    (he : finrank ℂ V - xs.tail.sum ≤ 1)
    (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
    (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))
    (z : Pol ι ⊗[ℂ] F.levels.Gr) (hz : Z.rawSymbol F z = 0) :
    ∃ n : ℕ, (algebraMap (Poly W) (Pol ι) q) ^ n • z ∈
      Relative.relations (Z.gradedCompact F hv hs) (d.graph F.levels.Gr) := by
  obtain ⟨T,hT⟩ := Z.target_lift d F hv hs q
  obtain ⟨n,hn⟩ := Relative.kill_kernel _ _ _ (Z.weighted_image F)
    (Z.weighted_kernel d F hv hs) (Z.weighted_presentation d F hv hs)
    (readout_ker _ _ _) (Z.rawSymbol_reduce F) hT (Z.target_clears d F h he hx hq hb) hz
  rw [Relative.scalar_power (k := ℂ) (algebraMap (Poly W) (Pol ι) q) n z] at hn
  exact ⟨n,hn⟩

end Model

end BMSZ.AC
