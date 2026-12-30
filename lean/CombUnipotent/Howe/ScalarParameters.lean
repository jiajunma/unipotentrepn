import CombUnipotent.Theory.SiegelLengthSignature
import CombUnipotent.Theory.SiegelCharacterStar
import CombUnipotent.Theory.SiegelLengthNative
import CombUnipotent.Analysis.IntegralTenHowe

/-! # Ambient grades and powers for arbitrary scalar generators -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

/-- Both grades have the actual source dimension plus the enlargement. -/
theorem ambient_grades {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    (F : Family A U R s xs q) (k : Cases s xs) :
  R.sig.p = q.1 + q.2 + kappa s xs.sum (q.1 + q.2) ∧
      R.sig.q = q.1 + q.2 + kappa s xs.sum (q.1 + q.2) := by
  have hAp : A.sig.p = q.1 := congrArg Prod.fst F.source
  have hAq : A.sig.q = q.2 := congrArg Prod.snd F.source
  have hUp := congrArg Prod.fst F.final
  have hUq := congrArg Prod.snd F.final
  change U.sig.p = q.1 + kappa s xs.sum (q.1 + q.2) at hUp
  change U.sig.q = q.2 + kappa s xs.sum (q.1 + q.2) at hUq
  constructor
  · rw [(F.d k).signature.left, hAq, hUp]
    ac_rfl
  · rw [(F.d k).signature.right, hAp, hUq]
    ac_rfl

/-- The ordinary orthogonal target has even dimension, including for metaplectic input. -/
theorem ambient_kind {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    (F : Family A U R s xs q) (k : Cases s xs)
    (split : R.sig.p = R.sig.q) :
  R.sig.kind = SiegelLength.target s := by
  have ha : A.sig.kind = s.dual := by
    rw [(F.d k).src, F.kind k]
  have hB : R.sig.kind ≠ .B := by
    intro hb
    have h := R.sig.valid
    rw [hb] at h
    change (R.sig.p + R.sig.q) % 2 = 1 at h
    omega
  have hk : R.sig.kind = s.dual ∨
      (R.sig.kind = .D ∧ (s.dual = .B ∨ s.dual = .D)) := by
    rcases (F.d k).signature.kinds with h | h
    · rcases h with ⟨hR, hA, hU⟩
      change R.sig.kind = .B ∨ R.sig.kind = .D at hR
      change A.sig.kind = .B ∨ A.sig.kind = .D at hA
      rw [ha] at hA
      rcases hR with hR | hR
      · exact (hB hR).elim
      · exact Or.inr ⟨hR, hA⟩
    · rcases h with ⟨hRA, hRU⟩
      exact Or.inl (hRA.trans ha)
  cases s <;> simp [Kind.dual, SiegelLength.target] at hk ⊢ <;> tauto

/-- The normalized exponent depends on the common grade and the kind. -/
theorem ambient_exponent {R : ClassicalGroup} {s : Kind} (split : R.sig.p = R.sig.q)
    (kind : R.sig.kind = SiegelLength.target s) :
  NativePlane.power R.sig + parameter s =
      if s = .B ∨ s = .D then ((R.sig.p : ℝ) + 1) / 2
      else if s = .C ∨ s = .M then ((R.sig.p : ℝ) - 1) / 2 else (R.sig.p : ℝ) / 2 := by
  cases s <;> norm_num [NativePlane.power, RootDensity.Signature.dim, ← split, Polar.Lie.sign, Polar.Lie.diagonal, kind, SiegelLength.target, Kind.dual, parameter] <;> ring

/-- Use the power equation on the given plane in positive dimension. -/
theorem natural_weight {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} (hψ : u.frame.native.Natural ψ)
    (pos : 0 < R.sig.dim) (t : u.frame.native.large) :
  ‖u.frame.native.char ψ t‖ = ‖SiegelCharacter.determinant u.frame.native t‖ ^
      (NativePlane.power R.sig + parameter s) := by
  have h := hψ.power.exponent _ _ _ _ _ _
  have e := u.frame.native.induced_power h pos t
  rw [← u.frame.native.siegel_block] at e
  exact e

/-- On the zero space every element preserves the plane, even on a cover. -/
theorem empty_evaluation {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ξ : u.frame.native.large →* ℂ} {L : Sections R} (b : ScalarSection u ξ L)
    (zero : R.sig.dim = 0) :
  Function.Injective (fun v : L.X ↦ b.compact v 1) := by
  have hfin : Module.finrank ℂ R.V = 0 := by
    rw [← R.space.gradingSignature_sum, R.native.matched.signature]
    exact zero
  haveI : Subsingleton R.V := by
    simpa only [Module.finrank_zero_iff] using hfin
  intro x y hxy
  apply b.inj
  apply ContinuousMap.ext
  intro a
  have ht : a.val ∈ u.frame.native.large := by
    apply (u.frame.native.parabolic a.val).mpr
    intro z hz
    have hzeq : z = (SiegelSeed.rep R a.val).val z := Subsingleton.elim _ _
    exact hzeq ▸ hz
  have hkey : ∀ v : L.X, b.compact v a =
      u.frame.native.char ξ (⟨a.val, ht⟩ : u.frame.native.large) * b.compact v 1 := by
    intro v
    have hf := b.formula v (⟨a.val, ht⟩ : u.frame.native.large) 1
    have htr := b.translate v a
    have harg : (⟨a.val, ht⟩ : u.frame.native.large).val * R.native.K.subtype 1 =
        R.native.K.subtype a := by
      simp
    rw [← htr, ← harg]
    exact hf
  change b.compact x 1 = b.compact y 1 at hxy
  rw [hkey x, hkey y, hxy]

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
