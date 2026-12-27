import CombUnipotent.Theory.GoodParameterScale

/-! # Extending compact signs by polar decomposition -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Analysis.Positive.ClassicalRoots

variable {S : Stage}

/-- A compact sign is constant on the positive factor. The resulting
continuous sign is multiplicative by deforming both arguments at once. -/
theorem extend (d : S.toClassicalGroup.CoverData)
    (χ : S.native.K →* ℂ) (hc : Continuous χ) (hs : ∀ k, χ k * χ k = 1) :
    ∃ ψ : UnitaryCharacter S.G, (∀ g, ψ.val g * ψ.val g = 1) ∧
      ∀ k : S.native.K, ψ.val k.val = χ k := by
  have : LocallyCompactSpace S.G := S.native.localG
  let f (g : S.G) := if e : g ∈ S.native.K then χ ⟨g,e⟩ else 0
  have he (k : S.native.K) : f k.val = χ k := dite_eq_left k.prop
  have hm (g) (hg : g ∈ S.native.K) (k) (hk : k ∈ S.native.K) :
      f (g*k) = f g * f k :=
    (he (⟨g,hg⟩ * ⟨k,hk⟩)).trans ((map_mul χ _ _).trans
      (congrArg₂ (· * ·) (he ⟨g,hg⟩).symm (he ⟨k,hk⟩).symm))
  obtain ⟨z,hz,hp⟩ := S.native.polar_character d.finite f hm
    (hc.congr fun k ↦ (he k).symm)
  have onK (k : S.native.K) : z k.val = χ k := by
    obtain ⟨_,γ,⟨U⟩,_⟩ := S.native.polar_axis d.finite 1
    simpa only [U.zero,mul_one] using (hp k γ U 0).trans (he k)
  have sq (g : S.G) : z g * z g = 1 := by
    obtain ⟨k,γ,⟨U⟩,rfl⟩ := S.native.polar_axis d.finite g
    rw [hp _ _ U]
    exact (congrArg₂ (· * ·) (he k) (he k)).trans (hs k)
  have mult (g h : S.G) : z (g*h) = z g * z h := by
    obtain ⟨a,u,⟨A⟩,rfl⟩ := S.native.polar_axis d.finite g
    obtain ⟨b,v,⟨B⟩,rfl⟩ := S.native.polar_axis d.finite h
    let w (t : ℝ) := z (a.val * u t * (b.val * v t))
    have hw : Continuous w := hz.comp ((continuous_const.mul A.cont).mul
      (continuous_const.mul B.cont))
    have m : w 0 = χ a * χ b := by
      rw [show w 0 = z (a.val * u 0 * (b.val * v 0)) from rfl,A.zero,B.zero,mul_one,mul_one]
      exact (onK (a*b)).trans (map_mul χ a b)
    have hsq (t : ℝ) : w t ^ 2 = 1 := (pow_two _).trans (sq _)
    have hv : w 1 * w 0 = 1 := Native.Extension.sign_unique
      (f := fun t ↦ w t * w 0) (hw.mul continuous_const) (sq _)
      (fun t ↦ by rw [mul_pow,hsq,hsq,mul_one])
    have hw₁ : w 1 = w 0 := by rw [← mul_one (w 1),← sq (a.val * u 0 * (b.val * v 0)),
      ← mul_assoc,hv,one_mul]
    rw [hp _ _ A,hp _ _ B]
    exact (hw₁.trans m).trans (congrArg₂ (· * ·) (he a).symm (he b).symm)
  refine ⟨⟨⟨⟨z,(onK 1).trans (map_one χ)⟩,mult⟩,hz,?_⟩,sq,onK⟩
  intro g
  change ‖z g‖ = 1
  rcases mul_self_eq_one_iff.mp (sq g) with e|e <;> simp [e]

end BMSZ.Theory.GoodParameter
