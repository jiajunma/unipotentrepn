import CombUnipotent.Theory.SiegelPowersSpan

/-! # Detection of a compact eigenvector by a pure creation power -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open SiegelCircle

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {hd : P.IsHoweDual Q} {l : ℕ} (D : Adapted (P.howeSpace Q hd) l)
open scoped InnerProductSpace

def coefficient (y : Model l) : Model l →ₗ[ℂ] ℂ where
  toFun x := Heisenberg.pairing x y
  map_add' x z := by simp [pairing_wave,inner_add_right]
  map_smul' a x := by simp [pairing_wave,inner_smul_right]

theorem nonzero {y : Model l} (hy : y ≠ 0) : Heisenberg.pairing y y ≠ 0 := by
  intro h
  rw [pairing_wave,inner_self_eq_zero] at h
  apply hy
  apply pairing_eq
  intro w
  rw [pairing_wave,pairing_wave,h,map_zero]

theorem unit {y : Model l} (hy : y ≠ 0) (T : Implementer l)
    {μ : ℂ} (he : T.op y = μ • y) : conj μ * μ = 1 := by
  have h := T.iso y y
  rw [he,pairing_wave,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,← pairing_wave] at h
  exact mul_right_cancel₀ (nonzero hy) (h.trans (one_mul _).symm)

theorem transfer {y : Model l} (hy : y ≠ 0) (T : Implementer l)
    {μ a : ℂ} (he : T.op y = μ • y) (x v : Model l)
    (hx : T.op x = (a*μ) • v) :
    a * coefficient y v = coefficient y x := by
  have h := T.iso x y
  rw [hx,he,pairing_wave,map_smul,map_smul,inner_smul_left,inner_smul_right,
    ← pairing_wave,mul_left_comm,mul_assoc,mul_left_comm μ,
    ← mul_assoc (conj μ),unit hy T he,one_mul] at h
  exact h

theorem separates (y : Model l)
    (h : ∀ w ∈ P.creation Q, ∀ n : ℕ,
      coefficient y (((op D w)^n) (Vacuum.vector l)) = 0) : y = 0 := by
  by_contra hy
  have ht : Continuous (fun x : Model l ↦ Heisenberg.pairing x y) := by
    simp_rw [pairing_wave]
    exact continuous_const.inner wave_cont
  exact nonzero hy (closure_minimal (fun _ hx ↦ span D (coefficient y) h hx)
    (isClosed_eq ht (continuous_const (y := (0:ℂ)))) (dense D y))

end BMSZ.Theory.SiegelPowers
