import CombUnipotent.Theory.SiegelCharacterNative

/-! # The ratio of two genuine characters and the two ordinary possibilities -/

noncomputable section

namespace BMSZ.Theory.SiegelCharacter
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

open Analysis.Symplectic.Two Diagonal.Forms
open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup}
  {D D' : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  {C : MatrixCoordinates A A₀} {C' : MatrixCoordinates U B₀} {C₀ : MatrixCoordinates R T}
  {s : Kind} {xs : DualPart} {q : Orbit.Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (p : NativePlane C C' C₀ F k m₀ Z)

theorem fourth (hs : s = .B ∨ s = .D) {ψ : p.large →* ℂ} (hψ : p.Natural ψ)
    (t : p.large) : ψ t ^ 4 = 1 := by
  rcases hs with rfl | rfl
  · exact hψ.power t
  · have h₂ : ψ t ^ 2 = 1 := hψ.power t
    rw [show 4 = 2 * 2 from rfl,pow_mul,h₂,one_pow]

theorem kernel_value {φ ψ : p.large →* ℂ} (hφ : p.Natural φ) (hψ : p.Natural ψ)
    (t : p.large) (ht : p.siegel.T t = 1) : φ t = ψ t := by
  by_cases hb : s = .B
  · by_cases h : t = 1
    · rw [h,map_one,map_one]
    · have he := (native_kernel p t).mp ht
      rw [hφ.genuine hb t he h,hψ.genuine hb t he h]
  · rw [p.siegel_faithful hb t ht,map_one,map_one]

/-- The two characters agree on the kernel also in type B, even though
neither character separately factors through the defining group. -/
theorem alternatives (hs : s = .B ∨ s = .D)
    {φ ψ : p.large →* ℂ} (hφ : p.Natural φ) (hψ : p.Natural ψ) :
    φ = ψ ∨ φ = ψ * sign p := by
  let χ := φ * reciprocal ψ
  have hn (t) : ψ t ≠ 0 := ((Group.isUnit t).map ψ).ne_zero
  have hk (t) (ht : p.siegel.T t = 1) : χ t = 1 := by
    change φ t * reciprocal ψ t = _
    rw [reciprocal_apply,
      kernel_value p hφ hψ t ht,mul_inv_cancel₀ (hn t)]
  have hq (t) : χ t ^ 4 = 1 := by
    change (φ t * reciprocal ψ t) ^ 4 = _
    rw [reciprocal_apply,mul_pow,inv_pow,fourth p hs hφ,fourth p hs hψ,inv_one,mul_one]
  have he : φ = ψ * χ := by
    apply MonoidHom.ext
    intro t
    change φ t = ψ t * (φ t * reciprocal ψ t)
    rw [reciprocal_apply,mul_left_comm,mul_inv_cancel₀ (hn t),mul_one]
  rcases ordinary_cases p.siegel p.paper (involution p hs) hk hq with h | h
  · exact .inl (by rwa [h,mul_one] at he)
  · exact .inr (by rwa [h] at he)

theorem different (hs : s = .B ∨ s = .D) (hn : 0 < R.sig.dim)
    (ψ : p.large →* ℂ) : ψ ≠ ψ * sign p := by
  have hp : 0 < Module.finrank ℂ p.X := by have := p.dim_X; omega
  obtain ⟨t,ht⟩ := negative p.siegel p.paper (involution p hs) hp
  intro h
  have he := DFunLike.congr_fun h t
  rw [MonoidHom.mul_apply,ht] at he
  apply (show (1 : ℂ) ≠ -1 by norm_num)
  exact mul_left_cancel₀ ((Group.isUnit t).map ψ).ne_zero ((mul_one _).trans he)

end BMSZ.Theory.SiegelCharacter
