import CombUnipotent.Howe.WeylScalars
import CombUnipotent.Howe.QuadraticMap

/-!
# The invariant algebra of an infinitesimal image

The commutation relations turn the two calculations on the
underlying vector space into an equality of operator algebras.
The infinitesimal operators need only have the correct commutators.
-/

noncomputable section
namespace BMSZ.Howe
open Module LinearMap
open scoped Classical

variable {E D : Type} [AddCommGroup E] [Module ℂ E] [Ring D] [Algebra ℂ D]
  {B : LinearMap.BilinForm ℂ E}

namespace CCR

variable (a : CCR B D) {n m : ℕ} {u v : D}

variable [FiniteDimensional ℂ E] [Nontrivial D]
  {H : ClassicalSpace E} (b : CCR H.B D) (G : Set (Module.End ℂ E))
  {A : Type} (σ : A → Module.End ℂ E) (ω : A → D)

theorem invariant_algebra (full : b.algebra = ⊤)
    (hg : ∀ g ∈ G, Function.Surjective g ∧ ∀ x y, H.B (g x) (g y) = H.B x y)
    (q : QuadraticInvariants G)
    (hσ : ∀ y, Centralizes G (σ y))
    (onto : ∀ T, Centralizes G T → (∀ x y, H.B x (T y) = H.B y (T x)) →
      ∃ z, σ z = T)
    (hω : ∀ y, b.moves (ω y) (σ y)) :
    b.fixed G = Algebra.adjoin ℂ (Set.range ω) := by
  have h := H.nondegenerate
  refine b.fixed_eq _ h full (fun g e ↦ (hg g e).2) q (Algebra.adjoin_le ?_) ?_
  · rintro _ ⟨y,rfl⟩ g e f k
    exact b.fixed_of_moves h full (hω y) g (hg g e).1 (hσ y g e) f k
  intro p hp
  obtain ⟨T,t,hd,hs⟩ := quadratic_map H hg hp
  obtain ⟨z,rfl⟩ := onto T t hs
  rw [funext hd]
  exact b.moment_symbol h full (Algebra.subset_adjoin (Set.mem_range_self z)) (hω z)

end CCR
end BMSZ.Howe
