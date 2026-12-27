import CombUnipotent.Analysis.IntegralLeviFibre

/-! # Normalization by the genuine half-determinant and the vacuum -/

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

open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {b : Kind}

def Correction (s : PolarOrbit.Cover G D) (η : G →* ℂ) :=
  ∃ m : ℤ, ∀ i, s.vacuum i * η i = gradeDet D (s.rep i) 1 ^ m

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem correction (v : Vacuum s t γ w z η ν) : Correction s η := by
  by_cases hc : γ = .C ∨ γ = .M
  · refine ⟨0,fun i ↦ ?_⟩
    have h := v.left i
    rw [ite_eq_left hc] at h
    rw [h.1,h.2,one_mul,zpow_zero]
  by_cases hD : γ = .D
  · refine ⟨((z.1:ℤ)-z.2)/2,fun i ↦ ?_⟩
    have h := v.left i
    rw [ite_eq_right hc,ite_eq_left hD] at h
    rw [h.1,h.2,mul_one]
  refine ⟨((z.1:ℤ)-z.2+1)/2,fun i ↦ ?_⟩
  have h := v.left i
  rw [ite_eq_right hc,ite_eq_right hD] at h
  have hB : γ = .Bplus ∨ γ = .Bminus := by cases γ <;> simp_all
  rw [h.1,half_add (char_nonzero η i) (v.odd_target hB),h.2]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem star_correction (v : StarVacuum s t) : Correction s 1 := by
  rcases D.d_cases with h|h
  · exact correction (v.dStar h)
  exact correction (v.cStar h)

structure ScalarRows (s : PolarOrbit.Cover G D) (y : Module.End ℂ W)
    (η : G →* ℂ) (χ : G → ℂ) where
  l : ℕ
  p : ℕ → ℤ
  q : ℕ → ℤ
  nil : y^l = 0
  inactive : ∀ n, (l ≤ n ∨ D.d = (-1:ℂ)^n ∧ D.ε ≠ D.d) → p n = 0 ∧ q n = 0
  formula : ∀ i, Central D y (s.rep i) → χ i = η i * ∏ n ∈ Finset.range l,
    row D y (s.rep i) n 1 ^ p n * row D y (s.rep i) n (-1) ^ q n

theorem scalar_rows (hr : Realizes D b) (hy : y ∈ D.p) (hn : IsNilpotent y)
    (hc : Correction s η) (ha : d.Algebraic) (L : Line d y χ) :
    Nonempty (ScalarRows s y η χ) := by
  obtain ⟨m,hm⟩ := hc
  obtain ⟨f,hf,e⟩ := matrix_character L ha
  obtain ⟨l,p,q,h₀,h₁,h₂⟩ := Graded.powers hr hy hn hf m
  refine ⟨⟨l,p,q,h₀,h₁,?_⟩⟩
  intro i hi
  apply mul_left_cancel₀ (char_nonzero s.vacuum i)
  rw [← e i hi,h₂,← mul_assoc,hm]

end BMSZ.Analysis.SectionTen.Moment.Cycle
