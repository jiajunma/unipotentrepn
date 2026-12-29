import CombUnipotent.AC.ReesAdjoinStable
import CombUnipotent.AC.ReesSpanStable
import CombUnipotent.AC.ReesCompactBound
import CombUnipotent.AC.ReesStableTop

/-! # Finite generation after forgetting the compact operators
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k B R G M : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    [Group G] [AddCommGroup M] [Module R M] [Module B M] [Module k M] [IsScalarTower k B M]
    (ι : B →ₐ[k] R) (u : G →* Rˣ) (hb : ∀ b x, ι b • (x : M) = b • x)
    (hg : Algebra.adjoin k (Set.range ι ∪ Set.range (fun g : G => (u g : R))) = ⊤)
    (hn : ∀ g b, ∃ c, (u g : R) * ι b = ι c * (u g : R))

include hb hg hn in
theorem finite_coordinates [Module.Finite R M]
    (hl : ∀ x : M, ∃ U : Submodule k M, FiniteDimensional k U ∧ ∀ g, (u g : R) • x ∈ U) :
    Module.Finite B M := by
  obtain ⟨T,hT⟩ := Module.Finite.fg_top (R := R) (M := M)
  obtain ⟨S,hS,hu⟩ :=
    bound_translates (B := B) (fun g x ↦ (u g : R) • x) hl T
  let W : Set M := {y | ∃ g, ∃ x ∈ T, (u g : R) • x = y}
  have hw : ∀ g, ∀ y ∈ W, (u g : R) • y ∈ W := by
    rintro g _ ⟨k,x,hx,rfl⟩
    exact ⟨g*k,x,hx,by rw [map_mul,Units.val_mul,mul_smul]⟩
  have hi : Submodule.span B W ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,x,hx,rfl⟩
    exact hu g x hx
  have ht := stable_top (Submodule.span B W)
    (generated_stable ι u hb hg _ (span_stable ι u hb hn W hw)) T hT (by
      intro x hx
      exact Submodule.subset_span ⟨1,x,hx,by rw [map_one,Units.val_one,one_smul]⟩)
  rw [ht] at hi
  exact ⟨(top_unique hi) ▸ hS⟩

end BMSZ.AC.Rees
