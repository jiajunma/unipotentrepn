import CombUnipotent.Analysis.IntegralJacobianStable

/-! # A first-order Euler operator kills nilpotents after localization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Jacobian
open Module LinearMap MvPolynomial

variable {R : Type*} [CommRing R] [Algebra ℂ R] {I m : Ideal R}
  {D : Derivation ℂ R R} {f g : R}

structure Euler (I m : Ideal R) (D : Derivation ℂ R R) : Prop where
  linear : ∀ f ∈ m, f - D f ∈ I ⊔ m^2
  raises : ∀ f ∈ I.radical, D f ∈ m * I.radical

omit [Algebra ℂ R] in
theorem step {a b : ℕ} (hf : f ∈ m^a) (hg : g ∈ I ⊔ m^b) :
    f * g ∈ I ⊔ m^(a+b) := by
  rw [pow_add]
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hg
  rw [mul_add]
  exact Submodule.add_mem _ (Ideal.mem_sup_left (I.mul_mem_left _ hz))
    (Ideal.mem_sup_right (Ideal.mul_mem_mul hf hw))

theorem Euler.weight (h : Euler I m D) (n : ℕ) (hn : 0 < n)
    (hf : f ∈ m^n) : (n:R) * f - D f ∈ I ⊔ m^(n+1) := by
  induction n,hn using Nat.le_induction generalizing f with
  | base => simpa only [Nat.cast_one,one_mul] using h.linear f (by rwa [pow_one] at hf)
  | succ n hn ih =>
    rw [pow_succ] at hf
    change f ∈ (m^n : Ideal R) • m at hf
    refine Submodule.smul_induction_on hf ?_ ?_
    case refine_2 =>
      intro x y hx hy
      rw [mul_add,map_add,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    case refine_1 =>
      intro x hx y hy
      have ha := step hx (h.linear y hy)
      have hb := step (show y ∈ m^1 by rwa [pow_one]) (ih hx)
      rw [show 1+(n+1)=n+1+1 from Nat.add_comm _ _] at hb
      rw [smul_eq_mul,D.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
      convert Submodule.add_mem _ ha hb using 1
      ring

theorem Euler.all_orders (h : Euler I m D) (hm : I.radical ≤ m)
    (n : ℕ) : I.radical ≤ I ⊔ m^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · rw [hn,Nat.zero_add,pow_one]
      exact hm.trans le_sup_right
    intro f hf
    obtain ⟨g,hg,r,hr,rfl⟩ := Submodule.mem_sup.mp (ih hf)
    have hrad : r ∈ I.radical := by
      simpa using I.radical.sub_mem hf (Ideal.le_radical hg)
    have hr' : D r ∈ I ⊔ m^(n+1) := by
      rw [pow_succ']
      apply (le_trans (Ideal.mul_mono_right ih) ?_ : m * I.radical ≤ I ⊔ m * m^n) (h.raises r hrad)
      rw [Ideal.mul_sup]
      exact sup_le_sup_right Ideal.mul_le_right _
    refine Submodule.add_mem _ (Ideal.mem_sup_left hg) ?_
    exact (by
      have h' := Submodule.add_mem _ (h.weight n (Nat.pos_of_ne_zero hn) hr) hr'
      rw [sub_add_cancel] at h'
      exact cancel_nat n hn h')

theorem Euler.local [IsNoetherianRing R] (h : Euler I m D) (hm : I.radical ≤ m)
    (hf : f ∈ I.radical) : ∃ r ∈ m, (1-r)*f ∈ I := by
  have hh : Ideal.Quotient.mk I f ∈ ⨅ n : ℕ, m^n • (⊤ : Submodule R (R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨g,hg,r,hr,rfl⟩ := Submodule.mem_sup.mp (h.all_orders hm n hf)
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hg,zero_add]
    have he : Ideal.Quotient.mk I r = r • (1:R ⧸ I) := by
      rw [Algebra.smul_def,mul_one]
      rfl
    rw [he]
    exact Submodule.smul_mem_smul hr (Submodule.mem_top)
  obtain ⟨r,hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m _).mp hh
  refine ⟨r,r.property,?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem,sub_mul,one_mul,map_sub,map_mul,sub_eq_zero]
  rw [Algebra.smul_def] at hr
  exact hr.symm

end BMSZ.Analysis.SectionTen.Moment.Jacobian
