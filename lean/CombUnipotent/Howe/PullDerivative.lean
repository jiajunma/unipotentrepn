import CombUnipotent.Howe.LinearPull
import CombUnipotent.Analysis.OpenCellClosureTensorDeriv

/-!
# Infinitesimal action of a linear pullback

Differentiate a one-parameter group at the origin, then translate
along it. The generator preserves the Schwartz space, so this
can be iterated to every order.
-/

noncomputable section
namespace BMSZ.Howe.LinearPull
open Analysis Analysis.OpenCell.Compact
open scoped SchwartzMap ContDiff

variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : G →* (E →L[ℝ] E)) (h : Continuous ρ)
    {p : ℝ → G} (hp : Direction p)

include hp h

theorem direction :
    ∃ D : E →L[ℝ] E, ∀ (t : ℝ) (x : E),
      HasDerivAt (fun s ↦ ρ (p s)⁻¹ x) (D (ρ (p t)⁻¹ x)) t := by
  have := FiniteDimensional.completeSpace ℝ E
  let β := fun t ↦ ρ (p t)⁻¹
  have hb : β 0 = 1 := by simp only [β,hp.zero,inv_one,map_one]
  have hm (s t) : β (s+t) = β s * β t := by
    simp only [β,add_comm s t,hp.add,mul_inv_rev,map_mul]
  have hd := (OneParam.differentiable β (h.comp hp.cont.inv) hb hm 0).hasDerivAt
  refine ⟨deriv β 0,fun t x ↦ ?_⟩
  have hh : HasDerivAt (fun s ↦ β (s+t) x) (deriv β 0 (β t x)) 0 := by
    have he : (fun s ↦ β (s+t) x) = fun s ↦ β s (β t x) := by
      funext s
      rw [hm]
      rfl
    rw [he]
    simpa using hd.clm_apply (hasDerivAt_const (0 : ℝ) (β t x))
  have ht : HasDerivAt (fun s ↦ β (s+t) x) (deriv β 0 (β t x)) (t-t) := by
    rw [sub_self]
    exact hh
  simpa only [sub_add_cancel] using ht.comp_sub_const t t

theorem smooth : OpenCell.Closure.Smooth (pull ρ ∘ p) := by
  obtain ⟨D,hd⟩ := direction ρ h hp
  have he (u : 𝓢(E,ℂ)) (x : E) (t : ℝ) :
      HasDerivAt (fun s ↦ pull ρ (p s) u x) (pull ρ (p t) (generator D u) x) t :=
    (u.smooth 1).differentiable (by simp) _ |>.hasFDerivAt.comp_hasDerivAt t (hd t x)
  have ht (u : 𝓢(E,ℂ)) (L : 𝓢(E,ℂ) →L[ℂ] ℂ) (t : ℝ) :
      HasDerivAt (fun s ↦ L (pull ρ (p s) u)) (L (pull ρ (p t) (generator D u))) t :=
    scalar_derivative (f := fun s ↦ pull ρ (p s) u)
      (d := fun s ↦ pull ρ (p s) (generator D u))
      ((strong ρ h _).comp hp.cont) (he u) L t
  intro u L
  change ContDiff ℝ ∞ fun t ↦ L (pull ρ (p t) u)
  rw [contDiff_infty]
  intro n
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact L.continuous.comp ((strong ρ h _).comp hp.cont)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (ht u L t).differentiableAt,by simp,?_⟩
    rw [show deriv (fun s ↦ L (pull ρ (p s) u)) =
        fun t ↦ L (pull ρ (p t) (generator D u)) from funext fun t ↦ (ht u L t).deriv]
    exact ih _

end BMSZ.Howe.LinearPull
