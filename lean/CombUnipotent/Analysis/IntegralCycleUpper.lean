import CombUnipotent.Analysis.IntegralCycleNormal

/-! # The geometric upper cycle is the combinatorial map on all source layers -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical
universe u
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}
variable {H G : Type*} [Group H] [Group G]
  {s : PolarOrbit.Cover G D} {t : PolarOrbit.Cover H C} {i : G} {k : H}
variable {η : G →* ℂ} {ν : H →* ℂ} {w z : Signs}
  {χ : G → ℂ} {y : Module.End ℂ W}
open BMSZ.Analysis.SectionTen.Moment BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

variable {M : Type u} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

variable {ι : Type u} [Fintype ι]
  [Algebra (Poly W) (MvPolynomial ι ℂ)] [Algebra (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) (Poly V) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly W) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)]
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {xs : DualPart} {ξ : ι → ℂ} {x : Module.End ℂ V}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
variable (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)
open Graded
variable {b : Kind} (A : Indexed s (source D xs)) (J : Indexed (dualCover t) (orbitRanks C xs))
  {φ : MarkedCycle →ₗ[ℤ] MarkedCycle}
variable {K : Type*} {ρ : K → G} {r : ℕ} [IsNoetherian (Poly W) M]
  (hc : Covers s ρ) (ha : d.Algebraic) (hm : power M (input D xs) r = ⊥)

include ha hm
theorem Indexed.source_valid (hn : Normal s η) :
    (((A.reduced hn).associated hc).via ρ).valid u :=
  valid_iff.mpr ⟨inferInstance,⟨r,hm⟩,u,rfl,d,ha⟩

theorem ordinary_upper
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (v : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (hs : ∀ n < r, OrdinaryLines η γ xs (d.layer (preserves d xs) n)) :
    (J.table ν).upper U c d r = MYD.formula (ordinary γ) xs D.gradingSignature
      C.gradingSignature (((A.reduced (normal_source v)).associated hc).value (u ∘ ρ)) := by
  have hv := A.source_valid hc ha hm (normal_source v)
  apply upper_eq (θ := (MYD.formula (ordinary γ) xs D.gradingSignature
    C.gradingSignature).toAddMonoidHom) U c (J.table ν) d hm hv
  intro n hn
  have : Module.Finite (Poly W) (power M (input D xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hi := layer_killed M (input D xs) n
  have hl := ha.layer (preserves d xs) n
  have he := (A.reduced (normal_source v)).thin hc hl (Associated.valid_layer hv _ n) hi
  refine (ordinary_lift U c A J hg hε hp v hl hi (hs n hn) (normal_source v)).trans ?_
  exact congrArg (MYD.formula _ _ _ _) he.symm

theorem star_upper
    (hr : Realizes C b) (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (v : StarVacuum s t)
    (hs : ∀ n < r, StarLines b xs (d.layer (preserves d xs) n)) :
    (J.table 1).upper U c d r = MYD.formula b xs D.gradingSignature
      C.gradingSignature (((A.reduced (star_normals v).1).associated hc).value (u ∘ ρ)) := by
  have hv := A.source_valid hc ha hm (star_normals v).1
  apply upper_eq (θ := (MYD.formula b xs D.gradingSignature
    C.gradingSignature).toAddMonoidHom) U c (J.table 1) d hm hv
  intro n hn
  have : Module.Finite (Poly W) (power M (input D xs) n) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have hi := layer_killed M (input D xs) n
  have hl := ha.layer (preserves d xs) n
  have he := (A.reduced (star_normals v).1).thin hc hl (Associated.valid_layer hv _ n) hi
  refine (star_lift U c A J hr hq hp v hl hi (hs n hn) (star_normals v).1).trans ?_
  exact congrArg (MYD.formula _ _ _ _) he.symm

end BMSZ.Analysis.SectionTen.Moment.Cycle
