import CombUnipotent.Theory.SiegelSeedPolar

/-! # The canonical continuous lift of the square map -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {R : ClassicalGroup} (H : R.CoverData)

abbrev rep (R : ClassicalGroup) : R.G →* R.space.realGroup := R.native.defining.data.rep

include H in
theorem small : ∃ z, ∀ g, rep R g = 1 → g = 1 ∨ g = z := by
  by_cases h : ∀ g, rep R g = 1 → g = 1
  · exact ⟨1,fun g hg ↦ Or.inl (h g hg)⟩
  push Not at h
  obtain ⟨z,hz,hn⟩ := h
  have hm : R.sig.kind = .M := by
    by_contra hi
    exact hn (H.standard.faithful hi (hz.trans (map_one (rep R)).symm))
  let a := H.standard.line
  refine ⟨z,fun g hg ↦ or_iff_not_imp_left.mpr (fun he ↦ ?_)⟩
  exact a.deck_eq hm hg hz ((a.deck hm hg he).trans (a.deck hm hz hn).symm)

def lift (a : R.space.realGroup) : R.G := (R.onto a).choose

theorem projects (a : R.space.realGroup) : rep R (lift a) = a := (R.onto a).choose_spec

def lifted (a : R.space.realGroup) : R.G := lift a * lift a

theorem over (a : R.space.realGroup) : rep R (lifted a) = a*a := by
  rw [lifted,map_mul,projects]

include H

theorem on_lift (g : R.G) : lifted (rep R g) = g*g :=
  RadicalCover.square_eq (small H) (projects _)

theorem at_one : lifted (1 : R.space.realGroup) = 1 := by
  rw [← map_one (rep R),on_lift H,mul_one]

theorem path {f : ℝ → R.space.realGroup}
    (hf : ∀ x (p : R.V →ₗ[ℂ] ℂ), Continuous fun t ↦ p ((f t).val x)) :
    Continuous fun t ↦ lifted (f t) := by
  have hp : Continuous fun t ↦ R.matrix.rep.symm (f t) :=
    R.matrix.path _ (fun x p ↦ by simp only [MulEquiv.apply_symm_apply]; exact hf x p)
  have hq : Continuous (fun a ↦ lifted (R.matrix.rep a)) := by
    apply (R.native.cover.openMap.isQuotientMap R.native.cover.cont
      R.native.cover.onto).continuous_iff.mpr
    change Continuous fun g : R.G ↦ lifted (rep R g)
    simp only [on_lift H]
    exact continuous_id.mul continuous_id
  simpa only [Function.comp_def,MulEquiv.apply_symm_apply] using hq.comp hp

theorem lift_comm {a : R.space.realGroup} {g : R.G} (h : Commute a (rep R g)) :
    Commute (lifted a) g :=
  RadicalCover.central_square (small H) (x := lift a) (y := g) (by rw [projects]; exact h)

theorem lift_inverse {a : R.space.realGroup} {g : R.G}
    (h : rep R g * a * (rep R g)⁻¹ = a⁻¹) :
    g * lifted a * g⁻¹ = (lifted a)⁻¹ := by
  have he : rep R (g * lift a * g⁻¹) = rep R (lift a)⁻¹ := by
    rw [map_mul,map_mul,projects,map_inv,map_inv,projects,h]
  simpa [lifted,mul_assoc] using RadicalCover.square_eq (small H) he

end BMSZ.Theory.SiegelSeed
