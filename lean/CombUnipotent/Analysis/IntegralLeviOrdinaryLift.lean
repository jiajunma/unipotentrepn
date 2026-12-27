import CombUnipotent.Analysis.IntegralLeviGeometry

/-! # Lifting arbitrary admissible fibres in every ordinary type -/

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
  (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
  (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
  (v : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
  (ha : d.Algebraic) (hI : input D xs ≤ Module.annihilator (Poly W) M)
  (hs : FibreData xs d)
include hg hε hp v ha hI hs

theorem ordinary_many_local :
    Local U c A J ν η d (ordinary γ)
      (MYD.formula (ordinary γ) xs D.gradingSignature C.gradingSignature) := by
  have hr := Realizes.ordinary hg hε
  have hD := hr.dual c.dual
  have spl (i : (source D xs).points) := splitting hD (A.slice i)
    ((source D xs).column i i.prop).nilpotent (normal_source v) (correction v) ha (hs i)
  constructor
  · intro i j F hf ht hno
    obtain ⟨L⟩ := spl i
    rw [L.source_term A i hD,map_sum,sum_apply]
    apply Finset.sum_eq_zero
    intro m _
    rw [ordinary_entry c hr hp (L.fits m) hf ht (L.typed m)]
    exact ite_eq_right (fun hp ↦ hno ((incident_iff c hr (J.slice j)
      ((orbitRanks C xs).column j j.prop) hf (L.fits m)).mpr hp.1))
  intro i j F hf ht z hz hy
  obtain ⟨L⟩ := spl i
  rw [L.source_term A i hD,map_sum,sum_apply]
  refine (ordinary_sum U c ha hI ((orbitRanks C xs).column j j.prop) hz
    (J.tests j) (J.stays j) (J.fits j) hf hy hg hε v ht L).trans ?_
  exact Finset.sum_congr rfl (fun m _ ↦
    (ordinary_entry c hr hp (L.fits m) hf ht (L.typed m)).symm)

theorem ordinary_many :
    (J.table ν).lift U c d = MYD.formula (ordinary γ) xs D.gradingSignature
      C.gradingSignature ((A.reduced (normal_source v)).value d) := by
  have hr := Realizes.ordinary hg hε
  apply Local.assemble U c A J (ordinary_many_local U c A J hg hε hp v ha hI hs) hr
  intro i
  apply (ordinary_table c hr hp).target
  rw [D.gradingSignature_sum]
  exact A.term_fibre d (hr.dual c.dual) i

end BMSZ.Analysis.SectionTen.Moment.Cycle
