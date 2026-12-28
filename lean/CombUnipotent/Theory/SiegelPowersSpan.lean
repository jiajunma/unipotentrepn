import CombUnipotent.Theory.SiegelPowersPolynomial

/-! # Testing a Schwartz functional on repeated creation in one direction -/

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

theorem commuting {w y : V →ₗ[ℂ] W} (hw : w ∈ P.creation Q) (hy : y ∈ P.creation Q) :
    Commute (op D w) (op D y) := by
  have he := P.homB_homL Q w y
  rw [(P.mem_creation_iff_eigen Q w).mp hw,(P.mem_creation_iff_eigen Q y).mp hy,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,Complex.I_mul_I,neg_one_smul] at he
  have hz : (P.howeSpace Q hd).B w y = 0 := neg_eq_self.mp he
  apply LinearMap.ext
  intro x
  change op D w (op D y x) = op D y (op D w x)
  rw [SiegelCircle.commute,hz,mul_zero,zero_smul,add_zero]

theorem polarize (L : Model l →ₗ[ℂ] ℂ)
    (h : ∀ w ∈ P.creation Q, ∀ n : ℕ, L (((op D w)^n) (Vacuum.vector l)) = 0)
    {r : ℕ} {x : Model l} (hx : Word D r x) :
    ∀ w ∈ P.creation Q, ∀ n : ℕ, L (((op D w)^n) x) = 0 := by
  induction hx with
  | empty => exact h
  | cons y hy _ ih =>
    intro w hw n
    apply extract (commuting D hy hw)
    intro z
    simpa only [map_add,map_smul] using
      ih _ ((P.creation Q).add_mem hw ((P.creation Q).smul_mem z hy)) (n+1)

theorem span (L : Model l →ₗ[ℂ] ℂ)
    (h : ∀ w ∈ P.creation Q, ∀ n : ℕ, L (((op D w)^n) (Vacuum.vector l)) = 0) :
    words D ≤ LinearMap.ker L := by
  apply Submodule.span_le.mpr
  rintro x ⟨n,hx⟩
  simpa using polarize D L h hx 0 (P.creation Q).zero_mem 0

end BMSZ.Theory.SiegelPowers
