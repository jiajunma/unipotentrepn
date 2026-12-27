import CombUnipotent.Analysis.IntegralThetaRank

/-! # Detecting the rank conditions by polynomial functions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {xs : DualPart}

/-- Vanishing polynomials on the Lie slice with the specified rank bounds. -/
def rankIdeal (D : Set (Module.End ℂ V)) (xs : DualPart) : Ideal (Poly V) where
  carrier := {p | ∀ x ∈ D, Below x xs → ev x p = 0}
  zero_mem' := fun _ _ _ ↦ map_zero _
  add_mem' := fun {p q} hp hq x hx h ↦ by rw [map_add,hp x hx h,hq x hx h,add_zero]
  smul_mem' := fun a p hp x hx h ↦ by rw [smul_eq_mul,map_mul,hp x hx h,mul_zero]

theorem write_poly {f : Module.End ℂ V → ℂ}
    (hf : f ∈ Zariski.functions (Module.End ℂ V)) :
    ∃ p : Poly V, ∀ x, ev x p = f x := by
  unfold Zariski.functions at hf
  induction hf using Algebra.adjoin_induction with
  | mem f h =>
    obtain ⟨l,rfl⟩ := h
    exact ⟨MvPolynomial.X l,fun x ↦ MvPolynomial.eval_X _⟩
  | algebraMap r => exact ⟨MvPolynomial.C r,fun x ↦ MvPolynomial.eval_C r⟩
  | add _ _ _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨p+q,fun x ↦ by rw [map_add,hp,hq]; rfl⟩
  | mul _ _ _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨p*q,fun x ↦ by rw [map_mul,hp,hq]; rfl⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {D : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)}

theorem below_of_zero {x : Module.End ℂ V}
    (hz : ∀ f ∈ rankIdeal D xs, ev x f = 0) : Below x xs := by
  intro n
  by_contra! h
  obtain ⟨f,hf,hu,hr⟩ := Zariski.lower x n
  obtain ⟨p,hp⟩ := write_poly hf
  have hm : p ∈ rankIdeal D xs := by
    intro y _ hy
    rw [hp]
    exact by_contra fun hn ↦ h.not_ge ((hr y hn).trans (hy n))
  exact one_ne_zero (hu.symm.trans ((hp x).symm.trans (hz p hm)))

theorem moment_vanish (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] V)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hd : xs.sum = finrank ℂ W)
    (ht : a.comp b ∈ T)
    (hz : ∀ f ∈ rankIdeal D (DualPart.momentDescent xs (finrank ℂ V)), ev (b.comp a) f = 0) :
    ∀ g ∈ rankIdeal T xs, ev (a.comp b) g = 0 :=
  fun _ hg ↦ hg _ ht (Below.transfer a b h hd (below_of_zero hz))

end BMSZ.Analysis.SectionTen.Moment
