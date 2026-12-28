import CombUnipotent.Theory.SiegelSeedCompact

/-! # The continuous quartic phase on the whole Siegel parabolic -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

theorem fourth {z : ℂ} (hn : z ≠ 0) (hs : conj (z ^ 2) = z ^ 2) :
    (z / ‖z‖) ^ 4 = 1 := by
  have h : z^4 = (‖z‖ : ℂ)^4 := by
    calc
      _ = z^2 * conj (z^2) := by rw [hs]; ring
      _ = _ := by
        rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Complex.ofReal_pow,
          Complex.ofReal_pow]
        ring
  rw [div_pow,h,div_self (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)))]

variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
variable (D : Frame R.space) (ph : d.Phases) (hm : R.sig.kind = .M)

def phase (g : R.G) := vacuum d (slice D g) / ‖vacuum d (slice D g)‖

theorem phase_continuous : Continuous (phase d D) := by
  have hc := (vacuum_continuous d).comp (continuous_slice D)
  exact hc.div hc.norm.ofReal (fun g ↦ Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (vacuum_ne d (slice D g))))

include ph

theorem phase_compact {g : R.G} (hg : Keeps D.X (rep R g)) (hk : g ∈ R.native.K) :
    phase d D g = vacuum d g := by
  rw [phase,slice_fixed ph.large D (D.compact_levi hg hk),vacuum_unit d hk,Complex.ofReal_one,
    div_one]

theorem phase_one : phase d D 1 = 1 := by
  have hx : Keeps D.X (rep R 1) := by rw [map_one]; exact fun _ h ↦ h
  rw [phase_compact d D ph hx R.native.K.one_mem,vacuum_one]

include hm

theorem phase_fourth {g : R.G} (hg : Keeps D.X (rep R g)) : phase d D g ^ 4 = 1 :=
  fourth (vacuum_ne d _) (levi_square d ph hm D (slice_levi D hg))

theorem phase_mul {a b : R.G} (ha : Keeps D.X (rep R a)) (hb : Keeps D.X (rep R b)) :
    phase d D (a*b) = phase d D a * phase d D b := by
  apply multiplicative ph.large D (phase_continuous d D)
    (fun _ ↦ phase_fourth d D ph hm) _ ha hb
  intro k hk hx l hl hy
  have hp : Keeps D.X (rep R (k*l)) := by rw [map_mul]; exact hx.mul hy
  rw [phase_compact d D ph hp (R.native.K.mul_mem hk hl),vacuum_left d hk,
    phase_compact d D ph hx hk,phase_compact d D ph hy hl]

theorem phase_deck (hb : S.sig.kind = .B) {z : R.G} (hz : rep R z = 1) (hn : z ≠ 1) :
    phase d D z = -1 := by
  have hx : Keeps D.X (rep R z) := by rw [hz]; exact fun _ h ↦ h
  rw [phase_compact d D ph hx (ker_compact hz),vacuum_deck d ph hm hb hz hn]

end BMSZ.Theory.SiegelSeed
