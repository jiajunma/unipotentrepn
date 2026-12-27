import CombUnipotent.Analysis.IntegralCycleEntries
import CombUnipotent.Analysis.IntegralMarkStarResult

/-! # The quaternionic output has no determinant tests -/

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

omit [FiniteDimensional ℂ V] in
theorem no_probes (T : RowTests t e) (hr : Realizes C b) (hq : quaternionic b) :
    IsEmpty T.rows := by
  refine ⟨fun i ↦ ?_⟩
  have hi := (T.active _).mp i.prop
  have h := hr.row.square
  rw [ite_eq_left hq,hi.1,hi.2.1,neg_one_square] at h
  norm_num at h

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem star_source (hr : Realizes C b) (hq : quaternionic b) (hd : C.IsHoweDual D) :
    D.ε = -D.d := by
  have h := hr.row.square
  rw [ite_eq_left hq] at h
  have hh := congrArg (· * C.d) h
  rw [mul_assoc,C.d_sq,mul_one,neg_one_mul] at hh
  rw [hd.ε_eq,hd.d_eq,hh]

variable [Module.Finite (Poly W) M]

theorem star_over (hr : Realizes C b) (hq : quaternionic b) (v : StarVacuum s t)
    (ha : d.Algebraic) (hI : input D xs ≤ Module.annihilator (Poly W) M)
    (hx : HasColumns x xs) (hz : ξ ∈ points C D xs β x)
    (T : RowTests (dualCover t) x) (hh : ∀ j, (t.rep (T.lift j)).conj x = x)
    (hR : Fits C x R) (hF : Fits C x F) (ht : MYD.Typed b F)
    (hy : C.momentRight D (β ξ) = y) (r : Reading s y E 1 χ)
    (L : Line d y χ) (h : LinearAdmissible r) :
    geometric U c d hx hh (weight T 1 R) F.marked = 1 := by
  subst y
  have hx' : C.momentLeft D (β ξ) = x := hz.1
  subst x
  choose l hl using fun j ↦ c.partner_exists s hx hz (hh j)
  rw [geometric_eq U c ha hI hx hz hh (fun j ↦ U.partner c d (hl j))]
  have ht' := survives_star r c.dual (c.polarized ξ) hx (fun n ↦ (hz.2 n).le)
    c.regular (star_source hr hq c.dual) v h
  have hh' : finrank ℂ (Output d t (β ξ)) = 1 :=
    (L.outputEquiv t ht').finrank_eq.trans (finrank_self ℂ)
  have hu := no_probes T hr hq
  have h' (j : T.rows) (w : Output d t (β ξ)) :
      (U.partner c d (hl j)).descended w = (1:ℂ) • w := isEmptyElim j
  rw [line_coefficient T hr hR hF ht 1 (χ := fun _ ↦ 1) h' (fun _ ↦ hh')]
  exact ite_eq_left ⟨(L.survives_iff t).mpr ht',fun j ↦ isEmptyElim j⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
