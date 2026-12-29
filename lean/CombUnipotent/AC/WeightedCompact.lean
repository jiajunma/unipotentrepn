import CombUnipotent.AC.WeightedTrace
import CombUnipotent.AC.BasisPair
import CombUnipotent.AC.LaurentCompact

/-! # The compact action and the reduction of Laurent sections -/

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

include Z in
theorem source_degree (g : G) : Fock.Degree (a g) := by
  obtain ⟨_,_,he⟩ := Z.actions.source g
  exact degree_of_pull he

theorem weighted_stable (g : G) (n : ℕ) (u : Pol ι ⊗[ℂ] X)
    (hu : u ∈ (Z.tensorRaising F.levels).layers.space n) :
    (Z.relative M hv hs).coeff g u ∈ (Z.tensorRaising F.levels).layers.space n := by
  change u ∈ level F.levels (TensorProduct.mk ℂ (Pol ι) X) n at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,m,p,x,hm,rfl⟩ := hz
    change (Z.relative M hv hs).coeff g (p.val ⊗ₜ[ℂ] x.val) ∈ _
    rw [Z.relative_compact]
    exact slot_mem F.levels (TensorProduct.mk ℂ (Pol ι) X)
      (adapted (a g) (Z.source_degree g) p)
      (show F.levels.space m from ⟨_,F.good.stable g m _ x.prop⟩) hm
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

def weightedCompact (g : G) : Operator (Z.weighted F) 0 :=
  constant (Z.tensor_exhaustive F.levels F.good.exhaustive) 0 (Z.weighted_stable F hv hs g)

def gradedCompact (g : G) : Module.End ℂ (Pol ι ⊗[ℂ] F.levels.Gr) :=
  (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).symm.toLinearMap.comp
    ((linearMove (Z.weighted_stable F hv hs g)).comp
      (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).toLinearMap)

theorem gradedCompact_read (g : G) (x : Pol ι ⊗[ℂ] F.levels.Gr) :
    let E := TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)
    E (Z.gradedCompact F hv hs g x) =
      linearMove (Z.weighted_stable F hv hs g) (E x) :=
  LinearEquiv.apply_symm_apply _ _

theorem weighted_compact (g : G) (u : (Z.weighted F).rees) :
    Z.weightedReduce F ((Z.weightedCompact F hv hs g).lift u) =
      Z.gradedCompact F hv hs g (Z.weightedReduce F u) := by
  apply (TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)).injective
  rw [Z.weighted_read,Z.gradedCompact_read,Z.weighted_read]
  exact constant_reduce _ _ _ _

end Model

end BMSZ.AC
