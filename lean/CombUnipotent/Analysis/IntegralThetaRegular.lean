import CombUnipotent.Analysis.IntegralThetaRadical

/-! # Rank-ideal stability under conjugation and transport in regular descent -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module BMSZ.Orbit MvPolynomial

variable {V W ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Fintype ι]
  {D : Set (Module.End ℂ V)} {T : Set (Module.End ℂ W)} {xs : DualPart}

def conjugate (e : V ≃ₗ[ℂ] V) (u : Coordinate V) : Coordinate V :=
  u.comp e.conj.toLinearMap

theorem conjugate_eval (e : V ≃ₗ[ℂ] V) (p : Poly V) (x : Module.End ℂ V) :
    ev x (rename (conjugate e) p) = ev (e.conj x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ev]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p u hp =>
    rw [map_mul,map_mul,hp,map_mul,rename_X]
    simp [ev,conjugate]

theorem conjugate_power (e : V ≃ₗ[ℂ] V) (x : Module.End ℂ V) (n : ℕ) :
    (e.conj x)^n = e.conj (x^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    ext y
    simp
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    ext y
    simp

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Below.conj (e : V ≃ₗ[ℂ] V) {x : Module.End ℂ V} (h : Below x xs) :
    Below (e.conj x) xs := by
  intro n
  apply le_trans _ (h n)
  rw [powerRank,conjugate_power,LinearEquiv.conj_apply]
  exact rank_through (((x^n).rangeRestrict).comp e.symm.toLinearMap)
    (e.toLinearMap.comp (x^n).range.subtype)

theorem rankIdeal_stable (e : V ≃ₗ[ℂ] V) (he : ∀ x ∈ D, e.conj x ∈ D)
    (p : Poly V) (hp : p ∈ rankIdeal D xs) : rename (conjugate e) p ∈ rankIdeal D xs := by
  intro x hx h
  rw [conjugate_eval]
  exact hp _ (he x hx) (h.conj e)

theorem regular_transport (D : Set (Module.End ℂ V))
    (a : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)) (b : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V))
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hd : xs.sum = finrank ℂ W)
    (ht : ∀ z, (a z).comp (b z) ∈ T) :
    letI := (pullback a b).toAlgebra
    letI := (pullback b a).toAlgebra
    ∃ l, Transport (MvPolynomial ι ℂ) (rankIdeal D (DualPart.momentDescent xs (finrank ℂ V)))
      (rankIdeal T xs) l := by
  let _ := (pullback a b).toAlgebra
  let _ := (pullback b a).toAlgebra
  exact Transport.of_radical (regular_radical a b D h hd ht) (Ideal.fg_of_isNoetherianRing _)

end BMSZ.Analysis.SectionTen.Moment
