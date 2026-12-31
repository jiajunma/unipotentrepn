import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Lattice parameters add under sums -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- Lattice parameters add under sums. -/
theorem lattice_parameter_add (hx : ∃ n : ℕ, t ^ n • x ∈ P) (hy : ∃ n : ℕ, t ^ n • y ∈ P) :
    ∃ n : ℕ, t ^ n • (x + y) ∈ P := by
  rcases hx with ⟨m, hm⟩
  rcases hy with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  have h₁ : t ^ n • (t ^ m • x) ∈ P := P.smul_mem (t ^ n) hm
  have h₂ : t ^ m • (t ^ n • y) ∈ P := P.smul_mem (t ^ m) hn
  have hadd : t ^ n • (t ^ m • x) + t ^ m • (t ^ n • y) ∈ P :=
    P.add_mem h₁ h₂
  have hs₁ : t ^ (m + n) = t ^ n * t ^ m :=
    (pow_add t m n).trans (mul_comm _ _)
  have hs₂ : t ^ (m + n) = t ^ m * t ^ n := pow_add t m n
  have hx_eq : t ^ (m + n) • x = t ^ n • (t ^ m • x) := by
    rw [hs₁, mul_smul]
  have hy_eq : t ^ (m + n) • y = t ^ m • (t ^ n • y) := by
    rw [hs₂, mul_smul]
  have heq : t ^ (m + n) • (x + y) =
      t ^ n • (t ^ m • x) + t ^ m • (t ^ n • y) := by
    rw [smul_add, hx_eq, hy_eq]
  rw [heq]
  exact hadd

end BMSZ.Theory.LeviExtension.Effective
