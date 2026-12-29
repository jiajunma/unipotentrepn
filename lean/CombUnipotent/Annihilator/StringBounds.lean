import CombUnipotent.Annihilator.InverseString
import CombUnipotent.Annihilator.PowerEnvelope
import CombUnipotent.Annihilator.StringSaturation

/-! # Finite spans for kernel and cokernel strings -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

namespace PowerEnvelope

/-- A uniform bound on a finite generating space suffices.
The Cartan and the off-root operators may form infinite sets. -/
theorem enclose (F : End ℂ V) (U : Submodule ℂ V) (hu : U.FG)
    (hn : ∀ x ∈ U, ∃ n : ℕ, (F^n) x = 0)
    (A : Set (End ℂ V)) (hA : ∀ g ∈ A, ∀ x ∈ U, g x ∈ U)
    (hd : ∀ g ∈ A, g * F - F * g ∈ A) :
    ∃ W : Submodule ℂ V, W.FG ∧ U ≤ W ∧ (∀ y ∈ W, F y ∈ W) ∧
      (∀ g ∈ A, ∀ y ∈ W, g y ∈ W) ∧
      (∀ (H : End ℂ V) (c : ℂ), (∀ y, H (F y) = F (H y) + c • F y) →
        (∀ y ∈ U, H y ∈ U) → ∀ y ∈ W, H y ∈ W) := by
  let W := Submodule.span ℂ {y | ∃ (n : ℕ) (x : V), x ∈ U ∧ (F^n) x = y}
  have hi : U ≤ W := fun x hx ↦ Submodule.subset_span ⟨0,x,hx,by rw [pow_zero]; rfl⟩
  have hf : ∀ y ∈ W, F y ∈ W := stable F U
  obtain ⟨m,hm⟩ := uniform F U hu hn
  exact ⟨W,finite F U hu m hm,hi,hf,nilradical F U W hi hf A hA hd,cartan F U W hi hf⟩

end PowerEnvelope

namespace InverseString

/-- No assumption on the eigenvalue, and the vector itself can be zero. -/
theorem generates (F E H : End ℂ V) (x : ℕ → V) (μ : ℂ)
    (hi : Function.Injective F) (hs : ∀ n : ℕ, F (x (n+1)) = x n)
    (hh : H (x 0) = μ • x 0) (he : E (x 0) = 0)
    (hc : ∀ y, H (F y) = F (H y) + (-2 : ℂ) • F y)
    (hb : ∀ y, E (F y) = F (E y) + H y) :
    ∃ m : ℕ, ∀ W : Submodule ℂ V, (∀ y ∈ W, F y ∈ W) →
      (∀ y ∈ W, E y ∈ W) → x m ∈ W → ∀ n, x n ∈ W := by
  have hw (n : ℕ) : H (x n) = (μ + 2 * (n : ℂ)) • x n := by
    rw [weights F x hi hs H μ _ hh hc]
    congr 1
    ring
  have hu := raising F x hi hs E H μ he hw hb
  obtain ⟨m,hm⟩ := cutoff μ
  exact ⟨m,saturate F E x hs _ hu m hm⟩

/-- The initial part of the string is finite and stable in the quotient. -/
theorem initial (F : End ℂ V) (x : ℕ → V) (m : ℕ)
    (h0 : x 0 = 0) (hs : ∀ n : ℕ, F (x (n+1)) = x n) :
    ∃ W : Submodule ℂ V, W.FG ∧ x m ∈ W ∧ (∀ y ∈ W, F y ∈ W) ∧
      ∀ g : End ℂ V, (∀ n, ∃ c : ℂ, g (x n) = c • x n) → ∀ y ∈ W, g y ∈ W := by
  let S := x '' Set.Iic m
  let W := Submodule.span ℂ S
  have hx (n : ℕ) (h : n ≤ m) : x n ∈ W := Submodule.subset_span ⟨n,h,rfl⟩
  refine ⟨W,Submodule.fg_span ((Set.finite_Iic m).image x),hx m le_rfl,?_,?_⟩
  · suffices h : W ≤ W.comap F from fun _ hy ↦ h hy
    apply Submodule.span_le.mpr
    rintro _ ⟨n,hn,rfl⟩
    change n ≤ m at hn
    change F (x n) ∈ W
    cases n with
    | zero => rw [h0,map_zero]; exact W.zero_mem
    | succ n => rw [hs]; exact hx _ (by omega)
  intro g hg
  suffices h : W ≤ W.comap g from fun _ hy ↦ h hy
  apply Submodule.span_le.mpr
  rintro _ ⟨n,hn,rfl⟩
  change g (x n) ∈ W
  obtain ⟨c,hc⟩ := hg n
  rw [hc]
  exact W.smul_mem c (hx n hn)

end InverseString
end BMSZ.Counting.Continuation.AV
