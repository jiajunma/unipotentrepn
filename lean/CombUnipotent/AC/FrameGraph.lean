import CombUnipotent.AC.TopGraph
import Mathlib.LinearAlgebra.Dual.Basis

/-! # The trace basis and the two differentials over the scalar field -/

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

namespace Affine.Frame

def axes : Basis δ ℂ Q.p :=
  d.basis.dualBasis.map ((pairing Q).toDual (pairing_nondegenerate Q)).symm

theorem axes_apply (i : δ) : d.axes i = traceDirection Q (d.linear i) := by
  rw [axes,Basis.map_apply,Basis.coe_dualBasis,traceDirection,d.agrees]

/-- Keep the actual trace equations on the unbalanced tensor product. -/
def graph (M : Type) [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] (i : δ) : Module.End ℂ (Pol ι ⊗[ℂ] M) :=
  let := (d.substitution ι).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
  let := d.scalar M
  let := d.scalar_tower (M := M)
  (Graph.step ℂ δ (Pol ι) M i).restrictScalars ℂ

variable {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M]

theorem graph_tmul (i : δ) (u : Pol ι) (m : M) :
    d.graph M i (u ⊗ₜ[ℂ] m) =
      u ⊗ₜ[ℂ] (MvPolynomial.X (R := ℂ) (d.linear i) • m) -
        (MvPolynomial.X (R := ℂ) (d.linear i) • u) ⊗ₜ[ℂ] m := by
  let := (d.substitution ι).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
  let := d.scalar M
  let := d.scalar_tower (M := M)
  rw [graph,LinearMap.restrictScalars_apply,Graph.step_tmul]
  have h₁ : (MvPolynomial.X i : (MvPolynomial δ ℂ)) • m =
      MvPolynomial.X (R := ℂ) (d.linear i) • m := by
    change d.ambient (MvPolynomial.X i) • m = _
    rw [ambient,aeval_X]
  have h₂ : (MvPolynomial.X i : (MvPolynomial δ ℂ)) • u =
      MvPolynomial.X (R := ℂ) (d.linear i) • u := by
    rw [Algebra.smul_def,Algebra.smul_def]
    change d.substitution ι (MvPolynomial.X i) * u = _
    rw [substitution,aeval_X]
  rw [h₁,h₂]

theorem graph_first (z : δ →₀ Pol ι ⊗[ℂ] M) :
    let := (d.substitution ι).toAlgebra
    let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
    let := d.scalar M
    let := d.scalar_tower (M := M)
    Graph.first (d.graph M) z = Graph.first (Graph.step ℂ δ (Pol ι) M) z := by
  dsimp only
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add _ _ a b => rw [map_add,map_add,a,b]
  | single i u => rw [Graph.first_single,Graph.first_single]; rfl

theorem graph_second (z : δ × δ →₀ Pol ι ⊗[ℂ] M) :
    let := (d.substitution ι).toAlgebra
    let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
    let := d.scalar M
    let := d.scalar_tower (M := M)
    Graph.second (d.graph M) z = Graph.second (Graph.step ℂ δ (Pol ι) M) z := by
  dsimp only
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add _ _ a b => rw [map_add,map_add,a,b]
  | single ij u =>
    obtain ⟨i,j⟩ := ij
    rw [Graph.second_single,Graph.second_single]
    rfl

end Affine.Frame

namespace Model

variable {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly V) M]
  {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
  (h : DualPart.RegularDescent xs (finrank ℂ V))
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
  (hm : Mixed.OnSlice Q M)
  (hs : Symbols.support Q M ⊆ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))

include h he hx hq hm hs Z in
theorem top_scalar_cycles (z : δ →₀ Pol ι ⊗[ℂ] M) (hz : Graph.first (d.graph M) z = 0) :
    ∃ n : ℕ, (algebraMap (Poly W) (Pol ι) q) ^ n • z ∈ (Graph.second (d.graph M)).range := by
  let := (d.substitution ι).toAlgebra
  let : IsScalarTower ℂ (MvPolynomial δ ℂ) (Pol ι) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((d.substitution ι).commutes c).symm
  let := d.scalar M
  let := d.scalar_tower (M := M)
  have h₀ : d.locus M ⊆ _ := (d.locus_eq hm).le.trans hs
  obtain ⟨n,u,hu⟩ := Z.top_graph_cycles d h he hx hq h₀ z ((d.graph_first z).symm.trans hz)
  exact ⟨n,u,(d.graph_second u).trans hu⟩

end Model

end BMSZ.AC
