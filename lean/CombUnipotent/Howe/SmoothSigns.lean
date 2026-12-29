import CombUnipotent.Howe.SmoothLift
import CombUnipotent.Theory.GoodParameterNegative

/-!
# Quadratic characters on the classical covers

The compact restriction determines every continuous sign function.
This also tests multiplicativity, one variable at a time. Thus a
quadratic compact character has a unique quadratic extension on the
actual group before any orbit or stage has been chosen.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

variable {S : ClassicalGroup} (d : S.CoverData)
include d

theorem signs_agree {f g : S.G → ℂ} (hf : Continuous f) (hg : Continuous g)
    (sf : ∀ x, f x * f x = 1) (sg : ∀ x, g x * g x = 1)
    (e : ∀ k : S.native.K, f k = g k) (x : S.G) : f x = g x := by
  obtain ⟨p,hp,rfl,hk⟩ := S.native.to_compact d.finite x
  have h₀ : f (p 0) * g (p 0) = 1 := by rw [e ⟨_,hk⟩,sg]
  have h := Native.Extension.sign_unique (f := fun t ↦ f (p t) * g (p t))
    ((hf.comp hp).mul (hg.comp hp)) h₀ (fun t ↦ by
      rw [mul_pow,pow_two,pow_two,sf,sg,mul_one])
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (sg (p 1))) (h.trans (sg (p 1)).symm)

theorem signs_mul {f : S.G → ℂ} (hf : Continuous f) (sf : ∀ x, f x * f x = 1)
    (e : ∀ k l : S.native.K, f (k.val*l.val) = f k * f l) (x y : S.G) :
    f (x*y) = f x * f y := by
  have s (u v) : (f u * f v) * (f u * f v) = 1 := by rw [mul_mul_mul_comm,sf,sf,mul_one]
  refine signs_agree d (f := fun u ↦ f (u*y)) (g := fun u ↦ f u * f y)
    (hf.comp (continuous_id.mul continuous_const)) (hf.mul continuous_const)
    (fun _ ↦ sf _) (fun _ ↦ s _ _) (fun k ↦ ?_) x
  exact signs_agree d (f := fun v ↦ f (k.val*v)) (g := fun v ↦ f k * f v)
    (hf.comp (continuous_const.mul continuous_id)) (continuous_const.mul hf)
    (fun _ ↦ sf _) (fun _ ↦ s _ _) (e k) y

theorem compact_sign (f : S.G → ℂ) (hc : Continuous fun k : S.native.K ↦ f k)
    (hm : ∀ k l : S.native.K, f (k.val*l.val) = f k * f l)
    (hs : ∀ k : S.native.K, f k * f k = 1) :
    ∃ χ : UnitaryCharacter S.G, (∀ x, χ.val x * χ.val x = 1) ∧
      ∀ k : S.native.K, χ.val k = f k := by
  have : LocallyCompactSpace S.G := S.native.localG
  obtain ⟨z,hz,he⟩ := S.native.polar_character d.finite f
    (fun x hx y hy ↦ hm ⟨x,hx⟩ ⟨y,hy⟩) hc
  have h (k : S.native.K) : z k = f k := by
    obtain ⟨_,γ,⟨u⟩,_⟩ := S.native.polar_axis d.finite 1
    simpa only [u.zero,mul_one] using he k γ u 0
  have sq (x : S.G) : z x * z x = 1 := by
    obtain ⟨k,γ,⟨u⟩,rfl⟩ := S.native.polar_axis d.finite x
    rw [he k γ u]
    exact hs k
  have m := signs_mul d hz sq (fun k l ↦ (h (k*l)).trans
    ((hm k l).trans (congrArg₂ (· * ·) (h k).symm (h l).symm)))
  have h₁ : z 1 = 1 := by simpa only [one_mul,sq] using m 1 1
  refine ⟨⟨⟨⟨z,h₁⟩,m⟩,hz,?_⟩,sq,h⟩
  intro x
  change ‖z x‖ = 1
  rcases mul_self_eq_one_iff.mp (sq x) with t|t <;> simp [t]

end BMSZ.Howe.SmoothTower
