import CombUnipotent.Analysis.IntegralCycleAssemble

/-! # Source terms on zero and one-dimensional fibres -/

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
open Graded
variable {b : Kind} (A : Indexed s (source D xs)) (J : Indexed (dualCover t) (orbitRanks C xs))
  {φ : MarkedCycle →ₗ[ℤ] MarkedCycle}

/-- The local representation-theoretic input on the source. -/
def OrdinaryLines (η : G →* ℂ) (γ : RootType) (xs : DualPart) (d : Polarized.Compatible s u) :=
  ∀ i : (source D xs).points, let y := (source D xs).matrix i; Subsingleton (Fibre M y) ∨
      ∃ (E : ILS) (χ : G → ℂ) (r : Reading s y E η χ),
        Nonempty (Line d y χ) ∧ Admissible r γ ∧
        Fits D y E ∧ MYD.Typed (ordinary γ).dual E

def StarLines (b : Kind) (xs : DualPart) (d : Polarized.Compatible s u) :=
  ∀ i : (source D xs).points, let y := (source D xs).matrix i; Subsingleton (Fibre M y) ∨
      ∃ (E : ILS) (χ : G → ℂ) (r : Reading s y E 1 χ),
        Nonempty (Line d y χ) ∧ LinearAdmissible r ∧
        Fits D y E ∧ MYD.Typed b.dual E

namespace Indexed

omit [FiniteDimensional ℂ W] in
theorem source_zero {ys : DualPart} {O : OrbitRanks W ys} (B : Indexed s O)
    (i : O.points) (h : Subsingleton (Fibre M (O.matrix i))) :
    B.term η d i = 0 :=
  (weight (B.tests i) η (B.base i)).zero (fun j ↦ d.fibre (fixes (B.tests i) j))

omit [FiniteDimensional ℂ W] in
theorem source_line {ys : DualPart} {O : OrbitRanks W ys} (B : Indexed s O)
    (i : O.points) (hr : Realizes D b)
    (hE : Fits D (O.matrix i) E) (ht : MYD.Typed b E)
    (r : Reading s (O.matrix i) E η χ) (L : Line d (O.matrix i) χ) :
    B.term η d i = generator E :=
  line_reading (B.tests i) hr (B.fits i) hE ht r
    (u := fun j ↦ d.fibre (fixes (B.tests i) j))
    (fun j ↦ L.scalar _ (fixes (B.tests i) j)) (L.trivialization.finrank_eq.trans (finrank_self ℂ))

variable [Module.Finite (Poly W) M]

theorem summand_zero (ha : d.Algebraic) (hI : input D xs ≤ Module.annihilator (Poly W) M)
    (i : (source D xs).points) (j : (orbitRanks C xs).points)
    (hz : ξ ∈ points C D xs β ((orbitRanks C xs).matrix j))
    (hy : C.momentRight D (β ξ) = (source D xs).matrix i)
    (h : Subsingleton (Fibre M ((source D xs).matrix i))) :
    J.summand U c ν d j = 0 := by
  have ht := (orbitRanks C xs).column j j.prop
  have he : Subsingleton (Fibre M (C.momentRight D (β ξ))) := hy.symm ▸ h
  unfold summand
  rw [geometric_eq U c ha hI ht hz (J.stays j) (matched U c d ht hz (J.stays j))]
  exact (weight (J.tests j) ν (J.base j)).zero _

end Indexed

end BMSZ.Analysis.SectionTen.Moment.Cycle
