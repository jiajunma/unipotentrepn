import CombUnipotent.Analysis.IntegralLeviOrdinaryLift

/-! # Lifting arbitrary admissible fibres in the quaternionic cases -/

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
  (hs : FibreData xs d)
include hr hq hp v ha hI hs

theorem star_many_local :
    Local U c A J 1 1 d b (MYD.formula b xs D.gradingSignature C.gradingSignature) := by
  have hD := hr.dual c.dual
  have spl (i : (source D xs).points) := splitting hD (A.slice i)
    ((source D xs).column i i.prop).nilpotent (star_normals v).1 (star_correction v) ha (hs i)
  constructor
  · intro i j F hf ht hno
    obtain ⟨L⟩ := spl i
    rw [L.source_term A i hD,map_sum,sum_apply]
    apply Finset.sum_eq_zero
    intro m _
    rw [star_entry hq hp (L.fits m) hf ht (L.typed m)]
    exact ite_eq_right (fun hp ↦ hno ((incident_iff c hr (J.slice j)
      ((orbitRanks C xs).column j j.prop) hf (L.fits m)).mpr hp))
  intro i j F hf ht z hz hy
  obtain ⟨L⟩ := spl i
  rw [L.source_term A i hD,map_sum,sum_apply]
  refine (star_sum U c ha hI ((orbitRanks C xs).column j j.prop) hz
    (J.tests j) (J.stays j) (J.fits j) hf hy hr hq v ht L).trans ?_
  apply Finset.sum_congr rfl
  intro m _
  have hu := (incident_iff c hr (J.slice j)
    ((orbitRanks C xs).column j j.prop) hf (L.fits m)).mp ⟨z,hz,hy⟩
  rw [star_entry hq hp (L.fits m) hf ht (L.typed m),ite_eq_left hu]

theorem star_many :
    (J.table 1).lift U c d = MYD.formula b xs D.gradingSignature
      C.gradingSignature ((A.reduced (star_normals v).1).value d) := by
  apply Local.assemble U c A J (star_many_local U c A J hr hq hp v ha hI hs) hr
  intro i
  obtain ⟨L⟩ := splitting (hr.dual c.dual) (A.slice i) ((source D xs).column i i.prop).nilpotent
    (star_normals v).1 (star_correction v) ha (hs i)
  have ht' : MYD.formula b xs D.gradingSignature C.gradingSignature =
      starTheta b xs C.gradingSignature (D.gradingSignature.1+D.gradingSignature.2-xs.tail.sum) := by
    cases b <;> first | rfl | contradiction
  rw [L.source_term A i (hr.dual c.dual),ht',D.gradingSignature_sum,map_sum]
  apply Submodule.sum_mem
  intro m _
  exact starTheta_target hq hp (L.typed m)
    (shape_of_fit (A.slice i) ((source D xs).column i i.prop) (L.fits m))
    (C.gradingSignature_sum.trans c.target.symm) hr.row.allowed

end BMSZ.Analysis.SectionTen.Moment.Cycle
