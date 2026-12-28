import CombUnipotent.Theory.WavefrontChainTensor

/-! # Transport of the completed theta quotient for a common strict predecessor -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X Y : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

variable {t : Theta S X x} {v : Theta S Y x} {p : Paint (x :: xs)}
  {f : X.E ≃L[ℂ] Y.E} {i : Model t.l ≃L[ℂ] Model v.l}

theorem lift_equivalent (hi : SameOscillator t v i)
    (h : t.Characters p) (h' : v.Characters p) (e : Equivalent X Y) : Equivalent t.rep v.rep := by
  obtain ⟨f,hf⟩ := e
  obtain ⟨ha,hb⟩ := same_signs h h'
  obtain ⟨l,hl⟩ := full_congr (a := fun g ↦
    CompletedTensor.map (v.input g) (Analysis.Symplectic.source v.Ω g)) (b := fun g ↦
    CompletedTensor.map (t.input g) (Analysis.Symplectic.source t.Ω g))
    (CompletedTensor.congr f i) (source_tensor hi hf ha)
  have hof (z) : l.symm ((differences t.Ω t.input).mkQ z) =
      (differences v.Ω v.input).mkQ (CompletedTensor.congr f i z) :=
    l.symm_apply_eq.mpr (hl z).symm
  refine ⟨l.symm,fun g x ↦ ?_⟩
  change l.symm (t.output g x) = v.output g (l.symm x)
  obtain ⟨z,rfl⟩ := (differences t.Ω t.input).mkQ_surjective x
  erw [hof z]
  change l.symm (t.after.val g • (differences t.Ω t.input).mkQ
      ((Analysis.Symplectic.target t.Ω).onTensor X.E g z)) =
    v.after.val g • (differences v.Ω v.input).mkQ
      ((Analysis.Symplectic.target v.Ω).onTensor Y.E g (CompletedTensor.congr f i z))
  erw [map_smul,hb,hof,target_tensor hi]
  rfl

end BMSZ.Theory.WavefrontRow
