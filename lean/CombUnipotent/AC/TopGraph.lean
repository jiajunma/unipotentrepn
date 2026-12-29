import CombUnipotent.AC.TopMoment

/-! # Tensor injections and degree-one exactness on the actual target rank open -/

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

open MvPolynomial Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

namespace Model

variable {M : Type} [AddCommGroup M] [Module (MvPolynomial δ ℂ) M]
  {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
  (h : DualPart.RegularDescent xs (finrank ℂ V))
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
  (hs : d.locus M ⊆ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))

include Z h he hx hq hs

theorem top_tensor_injective {N : Type} [AddCommGroup N] [Module (MvPolynomial δ ℂ) N]
    (f : M →ₗ[(MvPolynomial δ ℂ)] N) (hf : Function.Injective f) :
    let := (d.substitution ι).toAlgebra
    Function.Injective (f.lTensor (Localization.Away (algebraMap (Poly W) (Pol ι) q))) := by
  let := (d.substitution ι).toAlgebra
  exact Graph.tensor_away (Z.top_along d h he hx hq hs) f hf

theorem top_tensor_kernel {N : Type} [AddCommGroup N] [Module (MvPolynomial δ ℂ) N]
    (f : M →ₗ[(MvPolynomial δ ℂ)] N) (hf : Function.Injective f) :
    let := (d.substitution ι).toAlgebra
    ∀ w, f.lTensor (Pol ι) w = 0 → ∃ n : ℕ, (algebraMap (Poly W) (Pol ι) q) ^ n • w = 0 := by
  let := (d.substitution ι).toAlgebra
  exact Graph.tensor_torsion (Z.top_along d h he hx hq hs) f hf

variable [Module ℂ M] [IsScalarTower ℂ (MvPolynomial δ ℂ) M]

theorem top_graph_exact :
    let := (d.substitution ι).toAlgebra
    let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
    let D := Graph.step ℂ δ (Localization.Away (algebraMap (Poly W) (Pol ι) q)) M
    Function.Exact (Graph.second D) (Graph.first D) := by
  let := (d.substitution ι).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
  exact Graph.first_away ℂ δ (Pol ι) M (Z.top_along d h he hx hq hs)

theorem top_graph_cycles :
    let := (d.substitution ι).toAlgebra
    let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
    let D := Graph.step ℂ δ (Pol ι) M
    ∀ z, Graph.first D z = 0 →
      ∃ n : ℕ, (algebraMap (Poly W) (Pol ι) q) ^ n • z ∈ (Graph.second D).range := by
  let := (d.substitution ι).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
  exact Graph.first_torsion ℂ δ (Pol ι) M (Z.top_along d h he hx hq hs)

end Model

end BMSZ.AC
