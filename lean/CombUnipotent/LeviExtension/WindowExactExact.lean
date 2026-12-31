import CombUnipotent.LeviExtension.WindowExactKernel
import CombUnipotent.LeviExtension.WindowExactInjective
import CombUnipotent.LeviExtension.WindowExactSurjective
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Specialized window lemmas give the three compressed-map conclusions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module

variable {U V E F : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (b : E →ₗ[ℂ] U) (p : U →ₗ[ℂ] E) (c : F →ₗ[ℂ] V) (r : V →ₗ[ℂ] F)
    (i : U →ₗ[ℂ] V)
    {W J : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup J] [Module ℂ J]
    (d : J →ₗ[ℂ] W) (s : W →ₗ[ℂ] J) (q : V →ₗ[ℂ] W)

/-- Specialized window lemmas give the three compressed-map conclusions. -/
theorem window_exact_exact
    (hb : ∀ x : E, p (b x) = x) (hc : ∀ x : F, r (c x) = x)
    (hd : ∀ x : J, s (d x) = x)
    (hi : ∀ x : U, i (b (p x)) = c (r (i x)))
    (hq : ∀ x : V, q (c (r x)) = d (s (q x)))
    (he : LinearMap.ker q = LinearMap.range i) (hin : Function.Injective i)
    (hon : Function.Surjective q) :
    Function.Injective (r.comp (i.comp b)) ∧
      Function.Surjective (s.comp (q.comp c)) ∧
      LinearMap.ker (s.comp (q.comp c)) = LinearMap.range (r.comp (i.comp b)) := by
  have hBx : ∀ x : E, i (b x) = c (r (i (b x))) := by
    intro x
    have h := hi (b x)
    rw [hb x] at h
    exact h
  have hT : Function.Injective (r.comp (i.comp b)) := by
    intro x y hxy
    change r (i (b x)) = r (i (b y)) at hxy
    have hib : i (b x) = i (b y) := by
      rw [hBx x, hBx y, hxy]
    have hbb : b x = b y := hin hib
    calc
      x = p (b x) := (hb x).symm
      _ = p (b y) := by rw [hbb]
      _ = y := hb y
  have hS : Function.Surjective (s.comp (q.comp c)) := by
    intro y
    obtain ⟨v, hv⟩ := hon (d y)
    refine ⟨r v, ?_⟩
    change s (q (c (r v))) = y
    calc
      s (q (c (r v))) = s (d (s (q v))) := by rw [hq v]
      _ = s (q v) := hd (s (q v))
      _ = s (d y) := by rw [hv]
      _ = y := hd y
  have hqi : ∀ u : U, q (i u) = 0 := by
    intro u
    have hmem : i u ∈ LinearMap.ker q := by
      rw [he]
      exact LinearMap.mem_range.mpr ⟨u, rfl⟩
    exact LinearMap.mem_ker.mp hmem
  have hK : LinearMap.ker (s.comp (q.comp c)) =
      LinearMap.range (r.comp (i.comp b)) := by
    apply le_antisymm
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      change s (q (c z)) = 0 at hz
      have hqcz : q (c z) = 0 := by
        have h := hq (c z)
        rw [hc z] at h
        rw [hz, map_zero] at h
        exact h
      have hmem : c z ∈ LinearMap.range i := by
        rw [← he]
        exact LinearMap.mem_ker.mpr hqcz
      obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmem
      have hri : r (i u) = z := by
        rw [hu, hc z]
      rw [LinearMap.mem_range]
      refine ⟨p u, ?_⟩
      change r (i (b (p u))) = z
      calc
        r (i (b (p u))) = r (c (r (i u))) := by rw [hi u]
        _ = r (i u) := hc (r (i u))
        _ = z := hri
    · intro z hz
      rw [LinearMap.mem_range] at hz
      obtain ⟨x, hx⟩ := hz
      rw [LinearMap.mem_ker]
      change s (q (c z)) = 0
      rw [← hx]
      change s (q (c (r (i (b x))))) = 0
      have hq0 : q (c (r (i (b x)))) = 0 := by
        rw [← hBx x]
        exact hqi (b x)
      rw [hq0, map_zero]
  exact ⟨hT, hS, hK⟩

end BMSZ.Theory.LeviExtension.CompactBase
