import CombUnipotent.Theory.SiegelRankOneIntertwine

/-! # Injectivity and the missing compact type -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

namespace Algebra
variable {K I : Type} {χ : K → ℂ} [Fintype I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {W : Type}
  [AddCommGroup W] [Module ℂ W]
variable {A : ∀ i, Algebra χ (V i)} {B : Algebra χ W}
  {d : I → Bool} {v : ∀ i, V i} {w : I → W}
  (e : ∀ i, (A i).Extremal (d i) (v i)) (s : ∀ i, (A i).Simple)
  (u : ∀ i, B.Extremal (d i) (w i))

theorem injective (hd : Function.Injective d) : Function.Injective (joined e s u) := by
  let f := joined e s u
  let β := Pi.basis (fun i ↦ basis (e i) (s i))
  let a : (Σ _ : I, ℕ) → ℤ := fun p ↦ degree (d p.1) p.2
  have ha : Function.Injective a := by
    rintro ⟨i,n⟩ ⟨j,m⟩ h
    have he := degree_both (show degree (d i) n = degree (d j) m from h)
    obtain rfl := hd he.1
    obtain rfl := he.2
    rfl
  have li : LinearIndependent ℂ (f ∘ β) := by
    apply B.independent a ha
    · rintro ⟨i,n⟩
      change B.Weight (degree (d i) n)
        (joined e s u (Pi.basis (fun i ↦ basis (e i) (s i)) ⟨i,n⟩))
      rw [joined_basis]
      exact grade (u i) n
    · rintro ⟨i,n⟩
      exact fun h ↦ nonzero (u i) n ((joined_basis e s u i n).symm.trans h)
  intro x y he
  apply β.repr.injective
  apply linearIndependent_iff_injective_finsuppLinearCombination.mp li
  rw [← Finsupp.apply_linearCombination,← Finsupp.apply_linearCombination,
    β.linearCombination_repr,β.linearCombination_repr]
  exact he

/-- The scalar compact realization has multiplicity at most one. -/
def Thin (B : Algebra χ W) : Prop :=
  ∀ (n : ℤ) (x y : W), B.Weight n x → B.Weight n y → x ≠ 0 → ∃ c : ℂ, y = c • x

theorem covers (hd : Function.Surjective d) (ht : B.Thin) {n : ℤ} (hn : n ≠ 0)
    {y : W} (hy : B.Weight n y) : y ∈ (joined e s u).range := by
  obtain ⟨b,m,rfl⟩ := degree_exhaust hn
  obtain ⟨i,rfl⟩ := hd b
  obtain ⟨c,rfl⟩ := ht _ _ _ (grade (u i) m) hy (nonzero (u i) m)
  exact Submodule.smul_mem _ c ⟨_,joined_basis e s u i m⟩

variable (μ : W →ₗ[ℂ] ℂ) (hμ : ∀ b x, μ (B.step b x) = 0)

include hμ in
theorem vanishes {n : ℤ} (hn : n ≠ 0) {y : W} (hy : B.Weight n y) : μ y = 0 := by
  have hm := congrArg μ (B.bracket n y hy)
  rw [map_sub,hμ,hμ,sub_zero,map_smul,smul_eq_mul] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left
    (mul_ne_zero (by norm_num) (by exact_mod_cast hn))

include hμ in
theorem zero_mean (x : ∀ i, V i) : μ (joined e s u x) = 0 := by
  suffices μ.comp (joined e s u) = 0 from LinearMap.congr_fun this x
  apply (Pi.basis (fun i ↦ basis (e i) (s i))).ext
  rintro ⟨i,n⟩
  rw [LinearMap.comp_apply,joined_basis,LinearMap.zero_apply]
  apply vanishes μ hμ _ (grade (u i) n)
  cases d i <;> simp [degree,sign] <;> omega

end Algebra

end BMSZ.Theory.SiegelRankOne
