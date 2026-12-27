import CombUnipotent.Analysis.IntegralCycleEntries

/-! # The complete ordinary lift matrix for reduced modules of admissible lines -/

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
  (hs : OrdinaryLines η γ xs d)

include hg hε v ha hI in
theorem ordinary_over (hx : HasColumns x xs) (hz : ξ ∈ points C D xs β x)
    (T : RowTests (dualCover t) x) (hh : ∀ j, (t.rep (T.lift j)).conj x = x)
    (hR : Fits C x R) (hF : Fits C x F) (ht : MYD.Typed (ordinary γ) F)
    (hy : C.momentRight D (β ξ) = y) (he : Fits D y E) (hu : MYD.Typed (ordinary γ).dual E)
    (r : Reading s y E η χ) (L : Line d y χ) (h : Admissible r γ) :
    geometric U c d hx hh (weight T ν R) F.marked =
      if Descends F.unmark E.unmark ∧ MYD.Theta.Compatible γ (sig E.unmark) E F
      then 1 else 0 := by
  subst y
  rw [geometric_output U c ha hI hx hz T hh hg hε hR hF ht v r L]
  have hx' : C.momentLeft D (β ξ) = x := hz.1
  subst x
  apply if_congr _ rfl rfl
  exact proposition_9_4_ordinary r c.dual (c.polarized ξ) hx
    (fun n ↦ (hz.2 n).le) c.regular hg hε he hF ht hu v L h

include hg hε hp v ha hI hs
theorem ordinary_local :
    Local U c A J ν η d (ordinary γ)
      (MYD.formula (ordinary γ) xs D.gradingSignature C.gradingSignature) := by
  have hr := Realizes.ordinary hg hε
  constructor
  · intro i j F hf ht hno
    rcases hs i with h|⟨E,χ,r,⟨L⟩,h,he,hu⟩
    · rw [A.source_zero i h,map_zero]; rfl
    rw [A.source_line i (hr.dual c.dual) he hu r L,ordinary_entry c hr hp he hf ht hu]
    exact ite_eq_right (fun hp ↦ hno ((incident_iff c hr (J.slice j)
      ((orbitRanks C xs).column j j.prop) hf he).mpr hp.1))
  intro i j F hf ht z hz hy
  rcases hs i with h|⟨E,χ,r,⟨L⟩,h,he,hu⟩
  · rw [J.summand_zero U c ha hI i j hz hy h,A.source_zero i h,map_zero]
  rw [A.source_line i (hr.dual c.dual) he hu r L,ordinary_entry c hr hp he hf ht hu]
  exact ordinary_over U c hg hε v ha hI ((orbitRanks C xs).column j j.prop) hz
    (J.tests j) (J.stays j) (J.fits j) hf ht hy he hu r L h

theorem ordinary_lift (hn : Normal s η) :
    (J.table ν).lift U c d = MYD.formula (ordinary γ) xs D.gradingSignature
      C.gradingSignature ((A.reduced hn).value d) := by
  have hr := Realizes.ordinary hg hε
  apply Local.assemble U c A J (ordinary_local U c A J hg hε hp v ha hI hs) hr hn
  intro i
  apply (ordinary_table c hr hp).target
  rw [D.gradingSignature_sum]
  exact A.term_fibre d (hr.dual c.dual) i

end BMSZ.Analysis.SectionTen.Moment.Cycle
