import CombUnipotent.Theory.SiegelSymTwistParameters

/-! # Compact extensions on the symmetric matrix plane -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Analysis.Symplectic BMSZ.Analysis.Symplectic.Two
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open BMSZ.Theory.SiegelSymGeometry BMSZ.Theory.SiegelSymGeometry.GradeBasis
open BMSZ.Theory.SiegelSeed

/-- The symplectic ambient space has an orthonormal frame of the actual grade. -/
theorem symmetric_basis {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    (F : Family A U R s xs q) (k : Cases s xs)
    (hr : s = .B ∨ s = .D) :
  Nonempty (SiegelSymGeometry.GradeBasis R R.sig.p) := by
  apply GradeBasis.exists_basis
  · rw [R.native.matched.eps, Polar.Lie.sign, Polar.Lie.diagonal]
    rcases hr with hb | hd
    · rw [SiegelLift.metaplectic F k hb] <;> rfl
    · rw [SiegelBoundary.real_kind (F := F) k hd] <;> rfl
  · rw [R.native.matched.d, Polar.Lie.grading]
    rcases hr with hb | hd
    · rw [SiegelLift.metaplectic F k hb] <;> rfl
    · rw [SiegelBoundary.real_kind (F := F) k hd] <;> rfl
  · rw [R.native.matched.signature] <;> rfl

/-- A type D parameter has the constant or the orientation extension. -/
theorem ordinary_index {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} (hd : s = .D)
    (hψ : u.frame.native.Natural ψ) {n : ℕ} (e : SiegelSymGeometry.GradeBasis R n) :
  SiegelSymGeometry.Index u ψ 0 ∨ SiegelSymGeometry.Index u ψ 2 := by
  subst s
  have ht : u.frame.native.Natural 1 :=
    ⟨continuous_const, fun _ ↦ one_pow 2, fun h ↦ nomatch h⟩
  rcases SiegelCharacter.alternatives _ (.inr rfl) hψ ht with h | h
  · rw [h]
    exact Or.inl SiegelSymGeometry.Index.trivial
  · rw [h]
    exact Or.inr (SiegelSymGeometry.Index.other SiegelSymGeometry.Index.trivial e)

/-- The compact vacuum extends the genuine seed before introducing any auxiliary twist. -/
theorem vacuum_index {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
    {F : Family A U R s xs q} {k : Cases s xs} (u : F.Coordinates k)
    (hb : s = .B) :
  SiegelSymGeometry.Index u (SiegelSeed.character u.frame.native hb)
        (-(((F.S k).sig.p : ℤ) - (F.S k).sig.q)) := by
  let χ : R.native.K →* ℂ :=
    { toFun := fun a => SiegelSeed.vacuum (F.d k) a.val
      map_one' := SiegelSeed.vacuum_one _
      map_mul' := fun a b => SiegelSeed.vacuum_left _ a.prop _ }
  refine ⟨χ, ?_, ?_, ?_⟩
  · exact (SiegelSeed.vacuum_continuous _).comp continuous_subtypeVal
  · intro b
    exact SiegelSeed.phase_compact (F.d k) (SiegelSeed.native u.frame.native hb) (F.phase k)
      (SiegelSeed.keeps _ (inside u b)) b.val.prop
  · intro a
    change SiegelSeed.vacuum (F.d k) a.val ^ 4 = _
    set l := (F.phase k).large.standard.line with hl
    have h : l.value a.val ^ 2 = Quat.det R a :=
      l.square (SiegelLift.metaplectic F k hb) _ a.prop
    rw [SiegelSeed.compact_value _ (F.phase k) a.prop,
      SiegelLift.metaplectic F k hb, delta_apply, ← h]
    have hexp :
        -Symplectic.Two.exponent .M (Symplectic.Two.imbalance (F.S k).sig) =
          -(((F.S k).sig.p : ℤ) - (F.S k).sig.q) := by
      simp [Symplectic.Two.exponent, Symplectic.Two.imbalance, F.kind k, hb]
    rw [hexp]
    change
      (l.value a.val ^ (-(((F.S k).sig.p : ℤ) - (F.S k).sig.q))) ^ 4 =
        ((l.value a.val ^ 2) ^ 2) ^
          (-(((F.S k).sig.p : ℤ) - (F.S k).sig.q))
    rw [← pow_mul]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar
