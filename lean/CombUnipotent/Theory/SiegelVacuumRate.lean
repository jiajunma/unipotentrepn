import CombUnipotent.Theory.SiegelVacuumChart

/-! # Strict margins in both families of Lemma 7.9 -/

noncomputable section

namespace BMSZ.Theory.SiegelVacuum
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg Analysis.Positive
open MeasureTheory RootDensity QuotientDual ActualMargins Symplectic.Two
open Real (exp exp_pos)

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) {k κ : ℕ}
  (h : Appears S.sig A.sig U.sig k κ)

def margin (S R : ClassicalGroup) :=
  (R.sig.dim : ℝ) - 2 * S.sig.kind.nu S.sig.dim

include d h

theorem margin_eq :
    margin S R = if S.sig.kind = .Dstar ∨ S.sig.dim + 2 = k then 6 else 2 := by
  rw [margin,(h.ambient d.signature).1]
  rcases h.member with he | ⟨hs,he⟩
  · cases hs : S.sig.kind <;> simp [Kind.nu,Kind.doubled,← he] <;> ring
  rw [hs,← he]
  norm_num [Kind.nu,Kind.doubled]
  ring

theorem margin_strict : S.sig.kind.extra < margin S R := by
  rw [margin_eq d h]
  split <;> cases S.sig.kind <;> norm_num [Kind.extra]

omit d h in
theorem radial {a : ℝ} (ha : a < margin S R) :
    Integrable (fun g ↦ exp (S.sig.kind.alpha * a * Analysis.mass (S.native.coord g)) *
      rate S R g) S.dg := by
  let L := S.native.haar S.dg
  have hp := Positive.Data.mult_pos S.sig.kind
  have hb := (Kind.beta_pos S.sig.kind).le
  have ht := trivial_bounded hp.le hb S.native.hc
  have hm : S.sig.kind.nu S.sig.dim < -S.sig.kind.nu S.sig.dim + (R.sig.dim - a) := by
    unfold margin at ha
    linarith
  apply haar_one L.cartan (S.sig.restrictedDensity L.subset L.pos)
    S.native.hc hp hb ht hm _ _ zero_le_one
  · intro g
    rw [rate,Real.norm_eq_abs,abs_of_pos (mul_pos (exp_pos _) (exp_pos _)),
      ← Real.exp_add,one_mul,mul_one]
    change exp (_ + _) ≤ exp (_ * Analysis.mass (S.native.coord g))
    apply le_of_eq
    congr 1
    unfold Kind.alpha
    ring
  · unfold rate Analysis.mass
    exact Continuous.aestronglyMeasurable (by
      have := S.continuous
      fun_prop)

theorem rate_integrable : Integrable (rate S R) S.dg := by
  have hm : 0 < margin S R := by rw [margin_eq d h]; split <;> norm_num
  simpa using radial hm

end BMSZ.Theory.SiegelVacuum
