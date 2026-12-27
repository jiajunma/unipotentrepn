import CombUnipotent.Analysis.IntegralCycleLines

/-! # Coefficients of the printed maps at actual source and target matrices -/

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
  {aa : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {bb : TargetMove (Poly W) (Poly V) H aa}
  {α : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)} {β : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)}
  {xs : DualPart} {ξ : ι → ℂ} {x : Module.End ℂ V}

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
variable (U : PolynomialActions s t β aa bb) (c : Polarized C D xs α β)
open Graded
variable {b : Kind} (A : Indexed s (source D xs)) (J : Indexed (dualCover t) (orbitRanks C xs))
  {φ : MarkedCycle →ₗ[ℤ] MarkedCycle}

include c

theorem ordinary_table (hr : Realizes C (ordinary γ))
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs) :
    Pullback γ xs D.gradingSignature C.gradingSignature
      (MYD.formula (ordinary γ) xs D.gradingSignature C.gradingSignature) := by
  rw [formula_ordinary]
  exact ordinary_matrix hp (hr.dual c.dual).row.allowed hr.row.allowed
    (C.gradingSignature_sum.trans c.target.symm)

variable {i₀ : (source D xs).points} {j₀ : (orbitRanks C xs).points}

theorem ordinary_entry (hr : Realizes C (ordinary γ))
    (hp : Partition (BMSZ.Orbit.orthogonal (ordinary γ)) xs)
    (he : Fits D ((source D xs).matrix i₀) E) (hf : Fits C ((orbitRanks C xs).matrix j₀) F)
    (ht : MYD.Typed (ordinary γ) F) (hu : MYD.Typed (ordinary γ).dual E) :
    MYD.formula (ordinary γ) xs D.gradingSignature C.gradingSignature (generator E) F.marked =
      if Descends F.unmark E.unmark ∧ MYD.Theta.Compatible γ (sig E.unmark) E F
      then 1 else 0 := by
  have hy := ((orbitRanks_placed D _).2 i₀ i₀.prop).1
  have hx := ((orbitRanks_placed C _).2 j₀ j₀.prop).1
  have hcy := (source D xs).column i₀ i₀.prop
  have hcx := (orbitRanks C xs).column j₀ j₀.prop
  have hw := signature_eq hy hcy.nilpotent he
  have hs := shape_of_fit hy hcy he
  rw [← D.gradingSignature_sum] at hs
  rw [(ordinary_table c hr hp).generator_coeff hu hs hw.symm ht (shape_of_fit hx hcx hf)
    (signature_eq hx hcx.nilpotent hf).symm]
  simp only [hw]

omit c in
theorem star_entry (hq : quaternionic b) (hp : Partition (BMSZ.Orbit.orthogonal b) xs)
    (he : Fits D ((source D xs).matrix i₀) E) (hf : Fits C ((orbitRanks C xs).matrix j₀) F)
    (ht : MYD.Typed b F) (hu : MYD.Typed b.dual E) :
    MYD.formula b xs D.gradingSignature C.gradingSignature (generator E) F.marked =
      if Descends F.unmark E.unmark then 1 else 0 := by
  have hy := ((orbitRanks_placed D _).2 i₀ i₀.prop).1
  have hx := ((orbitRanks_placed C _).2 j₀ j₀.prop).1
  have hcy := (source D xs).column i₀ i₀.prop
  have hcx := (orbitRanks C xs).column j₀ j₀.prop
  have ht' : MYD.formula b xs D.gradingSignature C.gradingSignature =
      starTheta b xs C.gradingSignature (D.gradingSignature.1+D.gradingSignature.2-xs.tail.sum) := by
    cases b <;> first | rfl | contradiction
  rw [ht',D.gradingSignature_sum,signature_eq hx hcx.nilpotent hf]
  exact starTheta_coeff hq hp hu ht (shape_of_fit hy hcy he) (shape_of_fit hx hcx hf)

end BMSZ.Analysis.SectionTen.Moment.Cycle
