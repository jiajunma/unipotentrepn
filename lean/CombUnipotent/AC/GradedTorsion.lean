import CombUnipotent.AC.WeightedKernel
import CombUnipotent.AC.WeightedCompare
import CombUnipotent.AC.SymbolRelations
import CombUnipotent.AC.TopClass

/-! # The kernel of the actual comparison dies on each top rank open -/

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

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

namespace Model

variable {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
  (h : DualPart.RegularDescent xs (finrank ℂ V))
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))

include hv hs h he hb

/-- Each vector has its own exponent. The chosen product of rank
minors works before any one kernel vector is specified. -/
theorem graded_kernel_torsion (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
    (z : Theta (Poly V) (Poly W) a F.good.graded) (hz : Z.weightedMap F z = 0) :
    ∃ n : ℕ, q ^ n • z = 0 := by
  let D := Affine.frameOf (Module.finBasis ℂ Q.p)
  obtain ⟨w,rfl⟩ := Z.projectRaw_onto F z
  rw [Z.compare_raw] at hz
  obtain ⟨n,hn⟩ := Z.raw_kernel_power D F hv hs h he hx hq hb w hz
  have hw : Z.projectRaw F ((algebraMap (Poly W) (Pol ι) q) ^ n • w) = 0 :=
    Z.symbol_relations D F hv hs hn
  refine ⟨n,?_⟩
  rwa [← Z.projectRaw_smul,map_pow]

theorem graded_kernel_top :
    Bundles.TopZero P xs (Z.weightedMap F).ker := by
  apply Bundles.TopZero.of_kernel_powers
  intro y hp hy z hz
  have hy' : y ∈ shape P xs := ⟨hp.1,hy⟩
  obtain ⟨r,hr,hu,_⟩ := rank_open hy'
  exact ⟨r,by rw [hu]; exact one_ne_zero,Z.graded_kernel_torsion F hv hs h he hb hy' hr z hz⟩

end Model

end BMSZ.AC
