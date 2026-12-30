import CombUnipotent.AC.QuadraticRepresentatives

/-! # Transport of equations through the two quadratic maps

IT2a uses opposite directions on the source and target. The source
calculation only needs the order bound. The target uses strictness modulo
the right ideal at odd degrees. Neither step requires a nonzero quotient.
-/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Saturation Saturation.Rees Theory.MixedBound MvPolynomial
open scoped Classical

variable {R A D : Type} [Ring R] [Algebra ℂ R] [Ring A] [Algebra ℂ A]
  [Ring D] [Algebra ℂ D] (B : Filtered R) (φ : R →ₐ[ℂ] A)
  (F : ℕ → Submodule ℂ D) [SetLike.GradedMonoid F] (h : Monotone F)
  (comm : ∀ x y : Reduction F h, x * y = y * x)
  (ψ : R →ₗ[ℂ] D) (degree : ∀ x ∈ B.V, ψ x ∈ F 2)
  (unital : ψ 1 = 1)
  (prod : (∀ a b, ψ (a*b) = ψ a * ψ b) ∨ (∀ a b, ψ (a*b) = ψ b * ψ a))
  (H : Submodule Dᵐᵒᵖ D)

include unital prod degree in
theorem quadratic_order (i : ℕ) (u : R) (hu : u ∈ B.V^i) : ψ u ∈ F (2*i) := by
  induction i generalizing u with
  | zero =>
    rw [pow_zero] at hu
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hu
    rw [Algebra.algebraMap_eq_smul_one,map_smul,unital,Nat.mul_zero]
    exact Submodule.smul_mem _ _ (SetLike.one_mem_graded F)
  | succ i ih =>
    rw [pow_succ] at hu
    rw [Nat.mul_succ]
    refine Submodule.mul_induction_on (C := fun x ↦ ψ x ∈ F (2*i+2)) hu ?_ ?_
    · intro a ha b hb
      rcases prod with m | m
      · rw [m]
        exact SetLike.mul_mem_graded (ih a ha) (degree b hb)
      rw [m,add_comm (2*i)]
      exact SetLike.mul_mem_graded (degree b hb) (ih a ha)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

variable {ι : Type} (e : ι → B.V)

include unital prod in
/-- An equation in the source PBW fibre pulls back to the symbol ideal
of the incoming right ideal. -/
theorem source_equations (inside : ∀ u, φ u = 0 → ψ u ∈ H) (p : MvPolynomial ι ℂ) :
    letI := PBWImage.commRing B φ
    letI := commutativeReduction F h comm
    aeval (PBWImage.principal B φ ∘ e) p = 0 →
      aeval (secondSymbol B F h ψ degree ∘ e) p ∈ symbolIdeal F h H comm := by
  let _ := PBWImage.commRing B φ
  let _ := commutativeReduction F h comm
  intro hp
  obtain ⟨a,r,b,hr,hb,er,eb,ez⟩ :=
    simultaneous_representatives B φ F h comm ψ degree unital prod e p
  rw [← hr,PBWImage.reduce,quotient_coeff] at hp
  rw [← hb,symbol_test]
  constructor
  · rw [← Nat.mul_zero 2,eb]
    exact inside _ ((er 0).symm.trans hp.1)
  intro n
  rcases Nat.even_or_odd n with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [← two_mul,ez]
    exact ⟨0,Submodule.zero_mem _,by rw [sub_zero]; exact H.zero_mem⟩
  have he := hp.2 i
  change r.val.coeff (i+1) ∈ (B.V.map φ.toLinearMap)^i at he
  rw [← Submodule.map_pow B.V φ,er] at he
  obtain ⟨u,hu,eu⟩ := he
  change φ u = φ (a.val.coeff (i+1)) at eu
  have lo := quadratic_order B F ψ degree unital prod i u hu
  refine ⟨ψ u,h (Nat.le_succ _) lo,?_⟩
  rw [show 2*i+1+1 = 2*(i+1) by omega,eb,← map_sub]
  exact inside _ (by rw [map_sub,eu,sub_self])

include unital prod in
/-- Odd-level strictness on the target detects all PBW equations. -/
theorem target_equations (outside : ∀ u, ψ u ∈ H → φ u = 0)
    (strict : ∀ i u, u ∈ B.V^(i+1) → ∀ y ∈ F (2*i+1), ψ u - y ∈ H →
      ∃ v, ψ v ∈ H ∧ u - v ∈ B.V^i) (p : MvPolynomial ι ℂ) :
    letI := PBWImage.commRing B φ
    letI := commutativeReduction F h comm
    aeval (secondSymbol B F h ψ degree ∘ e) p ∈ symbolIdeal F h H comm →
      aeval (PBWImage.principal B φ ∘ e) p = 0 := by
  let _ := PBWImage.commRing B φ
  let _ := commutativeReduction F h comm
  intro hp
  obtain ⟨a,r,b,hr,hb,er,eb,_⟩ :=
    simultaneous_representatives B φ F h comm ψ degree unital prod e p
  rw [← hb,symbol_test] at hp
  rw [← hr,PBWImage.reduce,quotient_coeff]
  constructor
  · rw [er]
    apply outside
    rw [← eb,Nat.mul_zero]
    exact hp.1
  intro i
  obtain ⟨y,hy,ey⟩ := hp.2 (2*i+1)
  rw [show 2*i+1+1 = 2*(i+1) by omega,eb] at ey
  obtain ⟨v,hv,ev⟩ := strict i _ (a.prop (i+1)) y hy ey
  change r.val.coeff (i+1) ∈ (B.V.map φ.toLinearMap)^i
  rw [← Submodule.map_pow B.V φ,er]
  exact ⟨_,ev,by change φ (a.val.coeff (i+1) - v) = _; rw [map_sub,outside v hv,sub_zero]⟩

end BMSZ.AC.IdealTransfer
