import CombUnipotent.Theory.SiegelSeedPaths

/-! # A quartic function is multiplicative once it is so on the compact subgroup -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

theorem constant {f : ℝ → ℂ} (hc : Continuous f) (hf : ∀ t, f t ^ 4 = 1)
    (t : ℝ) : f 0 = f t := by
  have he : (Set.range f).Finite := by
    refine (show ({1,-1,Complex.I,-Complex.I} : Set ℂ).Finite by simp).subset ?_
    rintro _ ⟨x,rfl⟩
    have ht := hf x
    rw [show 4 = 2*2 from rfl,pow_mul,sq_eq_one_iff] at ht
    rcases ht with h|h
    · exact (sq_eq_one_iff.mp h).elim (fun e ↦ by simp [e]) (fun e ↦ by simp [e])
    · rw [← Complex.I_sq] at h
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).elim (fun e ↦ by simp [e]) (fun e ↦ by simp [e])
  exact ((isPreconnected_range hc).isDiscrete_iff_subsingleton.mp he.isDiscrete)
    (Set.mem_range_self _) (Set.mem_range_self _)

variable {R : ClassicalGroup} (H : R.CoverData) (D : Frame R.space)
variable {f : R.G → ℂ} (hf : Continuous f)
  (hq : ∀ g, Keeps D.X (rep R g) → f g ^ 4 = 1)

include H hf hq

theorem together {a : R.G} (ha : Keeps D.X (rep R a)) {b : R.G → R.G} (hb : Continuous b)
    (ht : ∀ g, Keeps D.X (rep R g) → Keeps D.X (rep R (b g))) :
    ∃ k ∈ R.native.K, Keeps D.X (rep R k) ∧ f a = f k ∧ f (b a) = f (b k) := by
  obtain ⟨k,hk,hx,h⟩ := reduce H D (fun g ↦ (f g,f (b g))) (by
    intro c hc hm t
    exact Prod.ext (constant (hf.comp hc) (fun x ↦ hq _ (hm x)) t)
      (constant (hf.comp (hb.comp hc)) (fun x ↦ hq _ (ht _ (hm x))) t)) ha
  exact ⟨k,hk,hx,Prod.mk.inj h⟩

theorem multiplicative
    (hm : ∀ a ∈ R.native.K, Keeps D.X (rep R a) →
      ∀ b ∈ R.native.K, Keeps D.X (rep R b) → f (a*b) = f a * f b)
    {a b} (ha : Keeps D.X (rep R a)) (hb : Keeps D.X (rep R b)) :
    f (a*b) = f a * f b := by
  obtain ⟨k,hk,hx,h₁,h₂⟩ := together H D hf hq ha (b := fun x ↦ x*b)
    (continuous_id.mul continuous_const)
    (fun g hg ↦ by rw [map_mul]; exact hg.mul hb)
  obtain ⟨l,hl,hy,h₃,h₄⟩ := together H D hf hq hb (b := fun x ↦ k*x)
    (continuous_const.mul continuous_id)
    (fun g hg ↦ by rw [map_mul]; exact hx.mul hg)
  exact h₂.trans (h₄.trans ((hm k hk hx l hl hy).trans (congrArg₂ (· * ·) h₁.symm h₃.symm)))

end BMSZ.Theory.SiegelSeed
