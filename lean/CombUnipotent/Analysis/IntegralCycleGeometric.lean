import CombUnipotent.Analysis.IntegralCycleOutput

/-! # The coefficient of an actual geometric summand at a nonempty fibre -/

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
variable (r : Reading s (C.momentRight D f) E η χ)
  (v : Vacuum s t γ w z η ν)
  (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
  (hk : ker f = ker (C.momentLeft D f)) (hn : IsNilpotent (C.momentLeft D f))
  (hg : C.d = ordinaryGrade (ordinary γ))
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

variable [Module.Finite (Poly W) M]

theorem geometric_output (ha : d.Algebraic) (hI : input D xs ≤ Module.annihilator (Poly W) M)
    (hx : HasColumns x xs) (hz : ξ ∈ points C D xs β x)
    (T : RowTests (dualCover t) x) (hh : ∀ j, (t.rep (T.lift j)).conj x = x)
    (hg : C.d = ordinaryGrade (ordinary γ)) (hε : C.ε = C.d)
    (hR : Fits C x R) (hF : Fits C x F) (ht : MYD.Typed (ordinary γ) F)
    (v : Vacuum s t γ w C.gradingSignature η ν)
    (r : Reading s (C.momentRight D (β ξ)) E η χ)
    (L : Line d (C.momentRight D (β ξ)) χ) :
    geometric U c d hx hh (weight T ν R) F.marked =
      if HasMark d t ν F (β ξ) then 1 else 0 := by
  have hx' : C.momentLeft D (β ξ) = x := hz.1
  subst x
  choose l hl using fun j ↦ c.partner_exists s hx hz (hh j)
  rw [geometric_eq U c ha hI hx hz hh (fun j ↦ U.partner c d (hl j))]
  have hd := c.dual
  have hf := c.polarized ξ
  have hk := full_image hd c.regular hx (fun n ↦ (hz.2 n).le)
  exact output_coefficient r v hd hf hk hx.nilpotent hg T hε hF L hR ht hl
    (signature_eq (C.momentLeft_mem_p D hd _ hf) hx.nilpotent hF)

end BMSZ.Analysis.SectionTen.Moment.Cycle
