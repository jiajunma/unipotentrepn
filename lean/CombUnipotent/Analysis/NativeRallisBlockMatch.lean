import CombUnipotent.Analysis.NativeRallisBlockPair

/-! # Equal nonzero traces identify two cyclic systems of finite matrices -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module
open scoped Classical

variable {V : Bool → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]

theorem match_blocks (M : Submodule ℂ (Blocks V)) (h : Cyclic M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a*b ∈ M)
    (he : ∀ a ∈ M, LinearMap.trace ℂ (V false) (a false) =
      LinearMap.trace ℂ (V true) (a true))
    (b : Blocks V) (hb : b ∈ M) (hn : LinearMap.trace ℂ (V false) (b false) ≠ 0) :
    ∃ e : V false ≃ₗ[ℂ] V true, ∀ a ∈ M, ∀ x, e (a false x) = a true (e x) := by
  have nz (i : Bool) : LinearMap.trace ℂ (V i) (b i) ≠ 0 := by
    cases i
    · exact hn
    rwa [← he _ hb]
  have : ∀ i, Nontrivial (V i) := by
    intro i
    by_contra hs
    have := not_nontrivial_iff_subsingleton.mp hs
    exact nz i ((congrArg (LinearMap.trace ℂ (V i)) (Subsingleton.elim _ 0)).trans (map_zero _))
  let : ∀ i, Module (multiplier M) (V i) := coordinate M
  have : ∀ i, IsScalarTower ℂ (multiplier M) (V i) := coordinate_tower M
  have : ∀ i, IsSimpleModule (multiplier M) (V i) := fun i ↦ coordinate_simple M h hm i
  by_cases hu : Nonempty (V false ≃ₗ[multiplier M] V true)
  · obtain ⟨u⟩ := hu
    exact ⟨u.restrictScalars ℂ,fun a ha x ↦ map_smul u (⟨a,hm a ha⟩ : multiplier M) x⟩
  obtain ⟨a,ha,hz⟩ := split_first (V := V) hu
  have hf : (a.val*b) false = b false := LinearMap.ext fun x ↦ ha (b false x)
  have ht : (a.val*b) true = 0 := LinearMap.ext fun x ↦ hz (b true x)
  have H := he _ (a.prop b hb)
  rw [hf,ht,map_zero] at H
  exact (hn H).elim

theorem match_generators {Λ : Type} (p : Λ → Blocks V)
    (h : ∀ i, ∀ x : V i, x ≠ 0 →
      Submodule.span ℂ (Set.range fun l ↦ p l i x) = ⊤)
    (hm : ∀ a b, p a * p b ∈ generated p)
    (he : ∀ l, LinearMap.trace ℂ (V false) (p l false) =
      LinearMap.trace ℂ (V true) (p l true))
    (l : Λ) (hn : LinearMap.trace ℂ (V false) (p l false) ≠ 0) :
    ∃ e : V false ≃ₗ[ℂ] V true, ∀ a x, e (p a false x) = p a true (e x) := by
  let F (i) : Blocks V →ₗ[ℂ] ℂ := (LinearMap.trace ℂ (V i)).comp (LinearMap.proj i)
  have hf : generated p ≤ (F false - F true).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact sub_eq_zero.mpr (he j)
  obtain ⟨e,hu⟩ := match_blocks (generated p) (generated_cyclic p h) (generated_mul p hm)
    (fun a ha ↦ sub_eq_zero.mp (hf ha)) (p l) (generator_mem p l) hn
  exact ⟨e,fun a ↦ hu _ (generator_mem p a)⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
