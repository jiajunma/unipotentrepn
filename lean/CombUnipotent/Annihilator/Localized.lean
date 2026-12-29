import CombUnipotent.Annihilator.Adjoint

/-!
# Annihilators through an ad-nilpotent localization

The denominator only needs to act injectively on the localized module.
The map into the localization is allowed to have a nonzero kernel.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module Polynomial BMSZ.Theory.Annihilator
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- The denominator-clearing property of a localization at powers of f. -/
structure Denominators (f : R) (M N : Fibre R) where
  loc : M.V →ₗ[ℂ] N.V
  linear (r x) : loc (M.d r x) = N.d r (loc x)
  inj : Function.Injective (N.d f)
  clear (x : N.V) : ∃ (n : ℕ) (v : M.V), ((N.d f)^n) x = loc v

namespace Denominators
variable {f : R} {M N : Fibre R} (t : Denominators f M N)
include t

/-- It suffices that the commutator already vanishes on the localization. -/
theorem step (a : R) (ha : a ∈ M.ann) (hc : f*a-a*f ∈ N.ann) : a ∈ N.ann := by
  have comm : Commute (N.d f) (N.d a) := by
    apply LinearMap.ext
    intro x
    have he := mem.mp hc x
    rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,sub_eq_zero] at he
    exact he
  apply mem.mpr
  intro x
  obtain ⟨n,v,hv⟩ := t.clear x
  have hi : Function.Injective ((N.d f)^n) := by
    clear hv
    induction n with
    | zero => rw [pow_zero]; exact Function.injective_id
    | succ n ih =>
      rw [pow_succ]
      exact ih.comp t.inj
  apply hi
  rw [map_zero]
  change (((N.d f)^n) * N.d a) x = _
  rw [(comm.pow_left n).eq,mul_apply_eq_comp,hv,← t.linear,mem.mp ha,map_zero]

/-- Descend on the coefficients of the polynomial exp(t ad f)a. -/
theorem preserves {a b : R} (e : AdPath f a b) (ha : a ∈ M.ann) : a ∈ N.ann := by
  obtain ⟨p,rfl,rfl,hp⟩ := e
  have recu := (AdPath.recurrence _ _).mp hp
  have hc (n : ℕ) : p.coeff n ∈ M.ann := by
    induction n with
    | zero => exact ha
    | succ n ih =>
      have hm : ((n : ℂ)+1) • p.coeff (n+1) ∈ M.ann := by
        rw [recu]
        exact M.ann.sub_mem (M.ann.mul_mem_left _ _ ih) (M.ann.mul_mem_right _ _ ih)
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hs : ((n : ℂ)+1)⁻¹ • (((n : ℂ)+1) • p.coeff (n+1)) ∈ M.ann := by
        rw [Algebra.smul_def]
        exact M.ann.mul_mem_left _ _ hm
      rwa [inv_smul_smul₀ hn] at hs
  have step' (m n : ℕ) (h : p.natDegree < m+n) : p.coeff n ∈ N.ann := by
    induction m generalizing n with
    | zero =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact N.ann.zero_mem
    | succ m ih =>
      apply t.step _ (hc n)
      rw [← recu,Algebra.smul_def]
      exact N.ann.mul_mem_left _ _ (ih _ (by omega))
  exact step' (p.natDegree+1) 0 (by omega)

end Denominators

namespace LieData
attribute [local instance 2000] LieRing.ofAssociativeRing
variable (D : LieData)

/-- Local nilpotence on the enveloping algebra via polynomial paths. -/
theorem ad_path (x : D.L) (n : ℕ) (hn : (LieAlgebra.ad ℂ D.L x)^n = 0) (r : D.U) :
    ∃ u, AdPath (D.gen x) r u := by
  have h : r ∈ Algebra.adjoin ℂ (Set.range D.gen) := by
    rw [show Algebra.adjoin ℂ (Set.range D.gen) = ⊤ from enveloping_generated D.L]
    trivial
  induction h using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨y,rfl⟩ := hr
    exact ⟨_,D.gen_exponential x y n hn⟩
  | algebraMap c => exact ⟨_,AdPath.scalar _ c⟩
  | add r s _ _ ih jh =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ := jh
    exact ⟨_,a.add b⟩
  | mul r s _ _ ih jh =>
    obtain ⟨_,a⟩ := ih
    obtain ⟨_,b⟩ := jh
    exact ⟨_,a.mul b⟩

theorem localized {M N : Fibre D.U} (x : D.L) (n : ℕ)
    (hn : (LieAlgebra.ad ℂ D.L x)^n = 0) (t : Denominators (D.gen x) M N) :
    M.ann ≤ N.ann := by
  intro a ha
  obtain ⟨b,hb⟩ := D.ad_path x n hn a
  exact t.preserves hb ha

end LieData
end BMSZ.Counting.Continuation.AV
