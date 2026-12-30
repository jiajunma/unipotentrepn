import CombUnipotent.Howe.ScalarOddIndex
import CombUnipotent.Howe.ScalarSkewChains
import CombUnipotent.Howe.ScalarSymAction
import CombUnipotent.Howe.ScalarTwists

/-! # Both chain conditions on the symmetric matrix planes -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

set_option maxHeartbeats 1800000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ψ ξ : u.frame.native.large →* ℂ} {L : Sections R}
open SiegelSymGeometry SiegelSymGeometry.GradeBasis

/-- The two orientations of the seed give the two odd indices. -/
theorem genuine_index (hb : s = .B) (hψ : u.frame.native.Natural ψ)
    {n : ℕ} (e : GradeBasis R n) :
    SiegelSymGeometry.Index u ψ 1 ∨ SiegelSymGeometry.Index u ψ 3 := by
  have ho := index_odd F k hb
  rcases SiegelCharacter.alternatives _ (.inl hb) hψ (SiegelSeed.natural _ hb) with h|h
  · rw [h]
    exact (vacuum_index u hb).quartic e ho
  rw [h]
  exact ((vacuum_index u hb).other e).quartic e (by omega)

/-- Construct the twist on this plane for the actual choice of natural character. -/
theorem symmetric_twist (hr : s = .B ∨ s = .D) (hψ : u.frame.native.Natural ψ)
    {n : ℕ} (e : GradeBasis R n) :
    ∃ (α : ℕ) (T : Twist u ψ), ∀ x, T.χ x ^ 4 = delta R x ^ α := by
  rcases hr with hb|hd
  · rcases genuine_index hb hψ e with h|h
    · exact ⟨1,SiegelSymGeometry.Index.realize (α := 1) h⟩
    exact ⟨3,SiegelSymGeometry.Index.realize (α := 3) h⟩
  rcases ordinary_index hd hψ e with h|h
  · exact ⟨0,SiegelSymGeometry.Index.realize (α := 0) h⟩
  exact ⟨2,SiegelSymGeometry.Index.realize (α := 2) h⟩

/-- On a symmetric matrix plane the fourth power is independent of orientation. -/
theorem symmetric_power (hr : s = .B ∨ s = .D) (hψ : u.frame.native.Natural ψ)
    (pos : 0 < R.sig.dim) (p : u.frame.native.large) :
    u.frame.native.char ψ p ^ 4 =
      ((‖SiegelCharacter.determinant u.frame.native p‖ : ℂ)^2)^(R.sig.p+1) := by
  rw [char_fourth hr hψ,natural_weight hψ pos,exponent F k,if_pos hr,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,← pow_mul,
    ← Real.rpow_mul_natCast (norm_nonneg _)]
  rw [show ((R.sig.p:ℝ) + 1) / 2 * (4:ℕ) = ((2 * (R.sig.p+1):ℕ):ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- A barrier spectrum of the given realization exists at the floor of the actual shift. -/
theorem symmetric_natural (b : ScalarSection u ψ L) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) (pos : 0 < R.sig.dim) :
    ∃ d, SiegelResidual.AtMost L.τ (SiegelBarrier.count R.sig.p d) := by
  obtain ⟨e⟩ := symmetric_basis F k hr
  obtain ⟨α,T,hT⟩ := symmetric_twist hr hψ e
  let D := e.picture b T
  have rows : D.Rows := D.congruence_rows (e.data b T).rotations
  have boosts : D.ShiftBoosts α := (e.adapted b T).shift_boosts hψ
    (symmetric_power hr hψ pos) rfl hT (e.standard u) (F.phase k).large
  let H := SiegelSymSpectrum.Picture.shiftSpectrum (e.types b T) (α := α) rfl rows boosts
  exact ⟨_,H.length b hψ⟩

/-- The B and D cases of the scalar constructor. No prescribed Siegel problem is needed. -/
theorem symmetric_chains (b : ScalarSection u ξ L) (hr : s = .B ∨ s = .D)
    (hψ : u.frame.native.Natural ψ) (c : ξ = ψ ∨ ξ = reciprocal ψ) :
    ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  rcases Nat.eq_zero_or_pos R.sig.dim with h|h
  · exact empty_chains b h
  apply chains_of_natural b hψ c
  intro Y S
  obtain ⟨_,hL⟩ := symmetric_natural S hr hψ h
  exact SiegelResidual.chains_of_bound hL

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
