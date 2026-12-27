import CombUnipotent.Analysis.IntegralLeviOutputSum

/-! # Coefficients of the arbitrary-rank geometric orbit summand -/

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
  (ha : d.Algebraic) (hI : input D xs ≤ Module.annihilator (Poly W) M)
  (hx : HasColumns x xs) (hz : ξ ∈ points C D xs β x)
  (T : RowTests (dualCover t) x) (hh : ∀ j, (t.rep (T.lift j)).conj x = x)
  (hR : Fits C x R) (hF : Fits C x F)
  (hy : C.momentRight D (β ξ) = y)

include ha hI hz hR hF hy

theorem ordinary_sum (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (v : Vacuum s t γ D.gradingSignature C.gradingSignature η ν)
    (ht : MYD.Typed (ordinary γ) F)
    (L : Splitting d y (ordinary γ).dual η) :
    geometric U c d hx hh (weight T ν R) F.marked =
      ∑ i, if Descends F.unmark (L.mark i).unmark ∧
        MYD.Theta.Compatible γ (sig (L.mark i).unmark) (L.mark i) F then 1 else 0 := by
  subst y
  have hx' : C.momentLeft D (β ξ) = x := hz.1
  subst x
  have hd := c.dual
  have hf := c.polarized ξ
  have hbelow : Below (C.momentRight D (β ξ)) (DualPart.momentDescent xs (finrank ℂ W)) :=
    fun n ↦ (hz.2 n).le
  have hk := full_image hd c.regular hx hbelow
  choose l hl using fun j ↦ c.partner_exists s hx hz (hh j)
  choose l' hl' hp using fun j ↦ (hl j).plain_partner hd hf hk
  rw [geometric_eq U c ha hI hx hz hh (fun j ↦ U.partner c d (hl' j))]
  refine (L.output_sum T (Realizes.ordinary hg hε) hR hF ht ν hl').trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply if_congr _ rfl rfl
  have he := L.fits i
  have h₁ := signature_eq (C.momentLeft_mem_p D hd _ hf) hx.nilpotent hF
  have h₂ := signature_eq (C.momentRight_mem_p D hd _ hf)
    (MomentTangent.source_columns hx hbelow c.regular).nilpotent he
  have had := (admissible_iff (L.read i) v).mpr (L.e i).square
  rw [all_probes (L.read i) v hd hf hk hx.nilpotent hg T hε hF hl' hp h₁,← h₂]
  exact readAt_iff (L.read i) v hd hf hk hx.nilpotent hg hε he hF ht (L.typed i) h₁
    (deleted_cancellation (L.read i) hd hf hx hbelow c.regular had hg)

theorem star_sum (hr : Realizes C b) (hq : quaternionic b) (v : StarVacuum s t)
    (ht : MYD.Typed b F) (L : Splitting d y b.dual 1) :
    geometric U c d hx hh (weight T 1 R) F.marked =
      ∑ _i : BasisIndex M y, (1:ℤ) := by
  subst y
  have hx' : C.momentLeft D (β ξ) = x := hz.1
  subst x
  choose l hl using fun j ↦ c.partner_exists s hx hz (hh j)
  rw [geometric_eq U c ha hI hx hz hh (fun j ↦ U.partner c d (hl j))]
  refine (L.output_sum T hr hR hF ht 1 hl).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have hu := no_probes T hr hq
  exact ite_eq_left ⟨survives_star (L.read i) c.dual (c.polarized ξ) hx (fun n ↦ (hz.2 n).le)
    c.regular (star_source hr hq c.dual) v ((linear_iff (L.read i)).mpr (L.e i).square),
    fun j ↦ isEmptyElim j⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle
