import CombUnipotent.Analysis.IntegralLeviCorrection

/-! # The full determinant formula at a nilpotent point -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}


open Characters

omit [FiniteDimensional ℂ V] in
theorem symplectic_row (i : Fin l) (hd : C.d = (-1:ℂ)^i.val) (hε : C.ε ≠ C.d) :
    (A.M i).space.d = 1 ∧ (A.M i).space.ε = -1 := by
  have h : (A.M i).space.d = 1 := by rw [← A.d,hd,signs]
  have e := A.square i
  rw [h,mul_one] at e
  refine ⟨h,?_⟩
  rw [← e]
  rcases C.ε_cases with a|a <;> rcases C.d_cases with b|b
  · exact (hε (a.trans b.symm)).elim
  · rw [a,b,one_mul]
  · rw [a,b,mul_one]
  · exact (hε (a.trans b.symm)).elim

theorem Frame.powers {H : Frame A} {χ : isotropy C H.X →* ℂ} (h : Levi.AlgebraicOn χ)
    (m : ℤ) : ∃ p q : ℕ → ℤ,
      (∀ n, (l ≤ n ∨ C.d = (-1:ℂ)^n ∧ C.ε ≠ C.d) → p n = 0 ∧ q n = 0) ∧
      ∀ g : isotropy C H.X, χ g = gradeDet C g.val 1 ^ m * ∏ n ∈ Finset.range l,
        row C H.X g.val n 1 ^ p n * row C H.X g.val n (-1) ^ q n := by
  choose j k hj hk using fun i : Fin l ↦ Levi.corrected (H.factor_algebraic h i)
    ((exponent 1 0 i.val : ℤ) * m) ((exponent 0 1 i.val : ℤ) * m)
  refine ⟨fun n ↦ if hn : n < l then j ⟨n,hn⟩ else 0,
    fun n ↦ if hn : n < l then k ⟨n,hn⟩ else 0,?_,?_⟩
  · intro n hn
    by_cases he : n < l
    · have hs := symplectic_row (A := A) ⟨n,he⟩ (hn.resolve_left (not_le_of_gt he)).1
        (hn.resolve_left (not_le_of_gt he)).2
      simpa only [dite_eq_left he] using hj ⟨n,he⟩ hs.1 hs.2
    simp only [dite_eq_right he,and_self]
  intro g
  have hg : Central C H.X g.val := g.prop.2
  have hD := factor_product hg H.mem H.power 1 0
  rw [Characters.factor,pow_one,pow_zero,mul_one] at hD
  rw [H.factors h,Finset.prod_fin_eq_prod_range,hD,← Finset.prod_zpow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun n hn ↦ ?_)
  let i : Fin l := ⟨n,Finset.mem_range.mp hn⟩
  simp only [dite_eq_left (Finset.mem_range.mp hn)]
  have e (a : ℂ) : row C H.X g.val n a =
      gradeDet (A.M i).space (H.retract g i).val a := H.row_proj g.prop.1 hg i a
  rw [mul_zpow,e 1,e (-1),← zpow_natCast,← zpow_natCast,← zpow_mul,← zpow_mul]
  exact hk i (H.retract g i)

theorem powers (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x)
    {χ : isotropy C x →* ℂ} (h : Levi.AlgebraicOn χ) (m : ℤ) :
    ∃ (l : ℕ) (p q : ℕ → ℤ), x^l = 0 ∧
      (∀ n, (l ≤ n ∨ C.d = (-1:ℂ)^n ∧ C.ε ≠ C.d) → p n = 0 ∧ q n = 0) ∧
      ∀ g : isotropy C x, χ g = gradeDet C g.val 1 ^ m * ∏ n ∈ Finset.range l,
        row C x g.val n 1 ^ p n * row C x g.val n (-1) ^ q n := by
  obtain ⟨_,A,H,rfl⟩ := frame_at hr hx hn
  obtain ⟨p,q,hp,hq⟩ := H.powers h m
  exact ⟨_,p,q,H.power,hp,hq⟩

end BMSZ.ClassicalSpace.PolarOrbit.Graded
