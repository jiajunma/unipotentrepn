import CombUnipotent.Analysis.IntegralCycleStarOver
import CombUnipotent.Analysis.IntegralCycleOrdinaryLift

/-! # The complete quaternionic lift matrix for reduced modules of admissible lines -/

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

variable [Module.Finite (Poly W) M]
  (hr : Realizes C b) (hq : quaternionic b)
  (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
  (v : StarVacuum s t)
  (ha : d.Algebraic) (hI : input D xs ≤ Module.annihilator (Poly W) M)
  (hs : StarLines b xs d)

include hr hq hp v ha hI hs

theorem star_local :
    Local U c A J 1 1 d b (MYD.formula b xs D.gradingSignature C.gradingSignature) := by
  constructor
  · intro i j F hf ht hno
    rcases hs i with h|⟨E,χ,r,⟨L⟩,h,he,hu⟩
    · rw [A.source_zero i h,map_zero]; rfl
    rw [A.source_line i (hr.dual c.dual) he hu r L,star_entry hq hp he hf ht hu]
    exact ite_eq_right (fun hp ↦ hno ((incident_iff c hr (J.slice j)
      ((orbitRanks C xs).column j j.prop) hf he).mpr hp))
  intro i j F hf ht z hz hy
  rcases hs i with h|⟨E,χ,r,⟨L⟩,h,he,hu⟩
  · rw [J.summand_zero U c ha hI i j hz hy h,A.source_zero i h,map_zero]
  have hu' := (incident_iff c hr (J.slice j)
    ((orbitRanks C xs).column j j.prop) hf he).mp ⟨z,hz,hy⟩
  rw [A.source_line i (hr.dual c.dual) he hu r L,star_entry hq hp he hf ht hu,
    ite_eq_left hu']
  exact star_over U c hr hq v ha hI ((orbitRanks C xs).column j j.prop) hz
    (J.tests j) (J.stays j) (J.fits j) hf ht hy r L h

theorem star_lift (hn : Normal s 1) :
    (J.table 1).lift U c d = MYD.formula b xs D.gradingSignature
      C.gradingSignature ((A.reduced hn).value d) := by
  apply Local.assemble U c A J (star_local U c A J hr hq hp v ha hI hs) hr hn
  intro i
  rcases hs i with h|⟨E,χ,r,⟨L⟩,h,he,hu⟩
  · rw [A.source_zero i h,map_zero]; exact Submodule.zero_mem _
  have ht' : MYD.formula b xs D.gradingSignature C.gradingSignature =
      starTheta b xs C.gradingSignature (D.gradingSignature.1+D.gradingSignature.2-xs.tail.sum) := by
    cases b <;> first | rfl | contradiction
  rw [A.source_line i (hr.dual c.dual) he hu r L,ht',D.gradingSignature_sum]
  exact starTheta_target hq hp hu
    (shape_of_fit (A.slice i) ((source D xs).column i i.prop) he)
    (C.gradingSignature_sum.trans c.target.symm) hr.row.allowed

end BMSZ.Analysis.SectionTen.Moment.Cycle
