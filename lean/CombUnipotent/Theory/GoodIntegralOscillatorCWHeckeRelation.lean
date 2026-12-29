import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeSpan
import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeWeak

/-! # Independence on the generating family itself -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

variable {Λ : Type} [Fintype ι] [∀ i, FiniteDimensional ℂ (V i)]
  (p : Λ → Blocks V)

theorem relation
    (h : ∀ i, ∀ x : V i, x ≠ 0 →
      Submodule.span ℂ (Set.range fun l ↦ p l i x) = ⊤)
    (hm : ∀ l k, p l * p k ∈ generated p)
    (hd : ∀ i j, (∀ l, LinearMap.trace ℂ (V i) (p l i) =
      LinearMap.trace ℂ (V j) (p l j)) → i = j)
    (hn : ∀ i, ∃ l, LinearMap.trace ℂ (V i) (p l i) ≠ 0)
    (z : ι → ℂ) (hz : ∀ l, ∑ i, z i * LinearMap.trace ℂ (V i) (p l i) = 0) :
    ∀ j, z j = 0 := by
  have : ∀ i, Nontrivial (V i) := by
    intro i
    obtain ⟨l,hl⟩ := hn i
    by_contra hc
    have := not_nontrivial_iff_subsingleton.mp hc
    exact hl ((congrArg (LinearMap.trace ℂ (V i)) (Subsingleton.elim _ 0)).trans (map_zero _))
  refine trace_relation (generated p) (generated_cyclic p h) (generated_mul p hm)
    (fun i j e ↦ hd i j fun l ↦ e _ (generator_mem p l)) ?_ z ?_
  · intro i
    obtain ⟨l,hl⟩ := hn i
    exact ⟨_,generator_mem p l,hl⟩
  let F : Blocks V →ₗ[ℂ] ℂ :=
    ∑ i, z i • ((LinearMap.trace ℂ (V i)).comp (LinearMap.proj i))
  have fe (a : Blocks V) : F a = ∑ i, z i * LinearMap.trace ℂ (V i) (a i) := by
    simp [F,LinearMap.sum_apply]
  have hF : generated p ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact (fe _).trans (hz l)
  intro a ha
  exact (fe a).symm.trans (hF ha)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
