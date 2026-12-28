import CombUnipotent.Theory.SiegelPowersCoefficient

/-! # Exclusion by a circle depending on the creation direction -/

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

/-- Only the orbit of one direction is needed. Its two components
have circle weights zero and one, and the required relative
vacuum weight is strictly positive. -/
def PositiveTest (y : Model l) : Prop :=
  ∀ w ∈ P.creation Q, ∃ (u v : V →ₗ[ℂ] W) (k : ℕ), 0 < k ∧
    ∀ z : ℂ, conj z * z = 1 → ∃ (T : Implementer l) (μ : ℂ),
      T.op y = μ • y ∧ T.op (Vacuum.vector l) = (z^k * μ) • Vacuum.vector l ∧
      ∀ x, T.op (op D w x) = (op D u + z • op D v) (T.op x)

theorem vanish (y : Model l) (ht : PositiveTest D y) : y = 0 := by
  by_cases hy : y = 0
  · exact hy
  apply separates D
  intro w hw n
  obtain ⟨u,v,k,hk,h⟩ := ht w hw
  apply opposite (A := op D u) (B := op D v) (coefficient y) n (Vacuum.vector l) hk
  intro z hz
  obtain ⟨T,μ,he,hv,ha⟩ := h z hz
  apply transfer hy T he
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ' _ n,pow_succ' _ n,mul_apply_eq_comp,mul_apply_eq_comp,ha,ih,map_smul]

end BMSZ.Theory.SiegelPowers
