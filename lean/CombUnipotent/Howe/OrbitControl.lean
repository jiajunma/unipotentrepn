import CombUnipotent.Analysis.NativeMass
import CombUnipotent.Analysis.NativeCategory

/-!
# Continuous seminorms with bounds in the same seminorm

For the native Cartan weight, taking the supremum of the weighted
orbit gives a cofinal family. Each resulting seminorm controls its
own translates by a continuous function of the group element.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Symplectic.RadialGrowth Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped NNReal

variable {G E : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)}

structure Controlled (π : G →* (E →L[ℂ] E)) where
  p : Seminorm ℂ E
  cont : Continuous p
  cost : G → ℝ
  pos : ∀ g, 0 < cost g
  continuous : Continuous cost
  bound : ∀ g x, p (π g x) ≤ cost g * p x

theorem envelope {w b : G → ℝ} (hw : ∀ g, 0 < w g) (hb : ∀ g, 0 < b g)
    (hc : Continuous b) (hm : ∀ g h, w (g*h) ≤ w g * b h)
    (p q : Seminorm ℂ E) (hq : Continuous q) (hp : ∀ g x, p (π g x) ≤ w g * q x) :
    ∃ a : Controlled π, p ≤ a.p := by
  let u (g : G) : ℝ≥0 := ⟨(w g)⁻¹, (inv_pos.mpr (hw g)).le⟩
  let r (g : G) : Seminorm ℂ E := u g • p.comp (π g).toLinearMap
  have hr (g x) : r g x = (w g)⁻¹ * p (π g x) := rfl
  have ht (g) : r g ≤ q := by
    intro x
    rw [hr]
    exact (inv_mul_le_iff₀ (hw g)).mpr (hp g x)
  have ha : BddAbove (Set.range r) := ⟨q, Set.forall_mem_range.mpr ht⟩
  let s := ⨆ g, r g
  have hs : Continuous s := Seminorm.continuous_of_le hq (ciSup_le ht)
  have he (g x) : p (π g x) ≤ w g * s x := by
    apply (inv_mul_le_iff₀ (hw g)).mp
    exact (le_ciSup ha g) x
  have hi (h x) : s (π h x) ≤ b h * s x := by
    rw [show s = ⨆ g, r g from rfl, Seminorm.iSup_apply ha]
    apply ciSup_le
    intro g
    rw [hr, ← mul_apply_eq_comp, ← map_mul, inv_mul_le_iff₀ (hw g), ← mul_assoc]
    exact (he (g*h) x).trans (mul_le_mul_of_nonneg_right (hm g h) (apply_nonneg s x))
  let c : ℝ≥0 := ⟨w 1, (hw 1).le⟩
  refine ⟨⟨c • s, continuous_const.mul hs, b, hb, hc, ?_⟩, ?_⟩
  · intro h x
    change w 1 * s (π h x) ≤ b h * (w 1 * s x)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hi h x) (hw 1).le
  intro x
  change p x ≤ w 1 * s x
  simpa only [map_one, one_apply_eq_self] using he 1 x

variable {A : ClassicalGroup} {ρ : A.G →* (E →L[ℂ] E)}

theorem controlled (a : SmoothModerate A ρ) (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ c : Controlled ρ, p ≤ c.p := by
  obtain ⟨n, q, hq, he⟩ := a.growth p hp
  obtain ⟨b, _, hs⟩ := A.mass_triangle
  let u (g : A.G) := Real.exp (b + mass (A.native.coord g))
  have hc : Continuous fun g ↦ mass (A.native.coord g) :=
    (A.native.native.continuous_mass A.sig A.native.matched.fits).comp A.native.cover.cont
  refine envelope (w := fun g ↦ weight A.native.coord g ^ n) (b := fun g ↦ u g ^ n)
    (fun g ↦ pow_pos (Real.exp_pos _) _) (fun g ↦ pow_pos (Real.exp_pos _) _)
    ((continuous_const.add hc).rexp.pow n) ?_ p q hq he
  intro g h
  rw [← mul_pow]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  unfold weight u
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr ((hs g h).trans_eq (by ring))

end BMSZ.Howe.Scale
