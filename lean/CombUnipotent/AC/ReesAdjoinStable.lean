import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Stability under the algebra of coordinate and compact operators
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k B R G M : Type} [Field k] [CommRing B] [Algebra k B]
    [Ring R] [Algebra k R] [Group G] [AddCommGroup M] [Module R M] [Module B M]
    (ι : B →ₐ[k] R) (u : G →* Rˣ) (hb : ∀ b x, ι b • (x : M) = b • x)

include hb in
theorem generated_stable (hg : Algebra.adjoin k (Set.range ι ∪ Set.range (fun g : G => (u g : R))) = ⊤)
    (S : Submodule B M)
    (hu : ∀ g, ∀ x ∈ S, (u g : R) • x ∈ S) (a : R) :
  ∀ x ∈ S, a • x ∈ S := by
  have ha : a ∈ Algebra.adjoin k (Set.range ι ∪ Set.range (fun g : G => (u g : R))) := by
    rw [hg]
    exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    intro x hx
    rcases ha with ⟨b, rfl⟩ | ⟨g, rfl⟩
    · rw [hb]
      exact S.smul_mem b hx
    · exact hu g x hx
  | algebraMap c =>
    intro x hx
    rw [← ι.commutes c, hb]
    exact S.smul_mem _ hx
  | add a b _ _ ha hb' =>
    intro x hx
    rw [add_smul]
    exact S.add_mem (ha x hx) (hb' x hx)
  | mul a b _ _ ha hb' =>
    intro x hx
    rw [mul_smul]
    exact ha _ (hb' x hx)

end BMSZ.AC.Rees
