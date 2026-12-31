import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # A power of t clears the scalar b -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- A power of t clears the scalar b. -/
theorem lattice_parameter_scalar
    (h : ∀ (a : A) (x : M), a • x = γ a • x)
    (hd : ∀ b : B, ∃ n : ℕ, ∃ a : A, b * γ t ^ n = γ a)
    (b : B) :
    (∃ n : ℕ, t ^ n • x ∈ P) → ∃ n : ℕ, t ^ n • (b • x) ∈ P := by
  intro hx
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, a, hb⟩ := hd b
  refine ⟨n + m, ?_⟩
  have hCD : (γ t) ^ (n + m) * b = γ a * (γ t) ^ m := by
    calc
      (γ t) ^ (n + m) * b = b * (γ t) ^ (n + m) := mul_comm _ _
      _ = b * ((γ t) ^ n * (γ t) ^ m) := by rw [pow_add]
      _ = (b * (γ t) ^ n) * (γ t) ^ m := by rw [mul_assoc]
      _ = γ a * (γ t) ^ m := by rw [hb]
  have hleft : t ^ (n + m) • (b • x) = ((γ t) ^ (n + m) * b) • x := by
    rw [h (t ^ (n + m)) (b • x), map_pow, ← mul_smul]
  have hright : a • (t ^ m • x) = (γ a * (γ t) ^ m) • x := by
    rw [h a (t ^ m • x), h (t ^ m) x, map_pow, ← mul_smul]
  rw [hleft, hCD, ← hright]
  exact P.smul_mem a hm

end BMSZ.Theory.LeviExtension.Effective
