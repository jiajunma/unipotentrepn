import CombUnipotent.Theory.SiegelSeedVacuum

/-! # Genuineness and the fourth root on the compact Levi -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)
variable (ph : d.Phases) (hm : R.sig.kind = .M)

theorem vacuum_unit {k : R.G} (hk : k ∈ R.native.K) : ‖vacuum d k‖ = 1 :=
  (Fock.vacuum_line d.D₀ (h := k) (g := 1) hk (Kernel.compact _).one_mem).2

theorem compact_value {k : R.G} (hk : k ∈ R.native.K) :
    vacuum d k = ph.large.standard.line.value k ^ (-exponent R.sig.kind (imbalance S.sig)) := by
  have ht := (d.normalization ph).doubled k hk 1 (Kernel.compact _).one_mem
  rw [vacuum,Oscillator.vacuum_eq,ht,pairing_wave,map_smul,inner_smul_right,
    ← pairing_wave,Heisenberg.unit,mul_one,zeta,CompactLine.one,one_zpow,mul_one]
  rfl

include ph hm

theorem vacuum_deck (hb : S.sig.kind = .B) {z : R.G} (hz : rep R z = 1) (hn : z ≠ 1) :
    vacuum d z = -1 := by
  rw [compact_value d ph (ker_compact hz)]
  exact (Fock.metaplectic_sign hm (.inl hb) ph.large.standard.line hz hn).2.trans
    (ite_eq_left hb)

theorem compact_square (D : Frame R.space) {g : R.G} (hg : Keeps D.X (rep R g))
    (hk : g ∈ R.native.K) : conj (vacuum d g ^ 2) = vacuum d g ^ 2 := by
  have he : conj (gradeDet R.native.defining g) = gradeDet R.native.defining g :=
    D.det_real hg hk
  rw [compact_value d ph hk]
  have hs (x : ℂ) (a : ℤ) : (x^a)^2 = (x^2)^a := by
    rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,mul_comm a]
  rw [hs,ph.large.standard.line.square hm g hk,map_zpow₀,he]

theorem levi_square (D : Frame R.space) {g : R.G} (hg : D.Levi (rep R g)) :
    conj (vacuum d g ^ 2) = vacuum d g ^ 2 := by
  obtain ⟨b,_,_,hb,hi,hk⟩ := polar ph.large D hg
  let k := g * (b (1/4))⁻¹
  have hx : Keeps D.X (rep R k) := by
    rw [show k = g * (b (1/4))⁻¹ from rfl,map_mul,map_inv]
    exact hg.1.mul (hb _).inv
  have he : vacuum d g = vacuum d k * vacuum d (b (1/4)) :=
    ((congrArg (vacuum d) (inv_mul_cancel_right g (b (1/4)))).symm.trans (vacuum_left d hk _))
  rw [he,mul_pow,map_mul,compact_square d ph hm D hx hk,map_pow,vacuum_real d (hi _)]

end BMSZ.Theory.SiegelSeed
