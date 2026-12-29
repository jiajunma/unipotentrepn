import CombUnipotent.Howe.ColumnSource
import CombUnipotent.Howe.VacuumNative

/-!
# Continuous joint maps detected by the compact vacuum character

All tests on the oscillator use the simple source with the inverse
compact character. The target can be any smooth object of moderate
growth. Neither openness of a map nor surjectivity is required here.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic Heisenberg
open BMSZ.Analysis.SectionTen.Moment

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y Z : Action S.G}
  (m : P.HasVacuumType (operators X))

theorem vacuum_test (sx : X.Simple) (b : P.smoothPair.Joint X Y) (hb : b.Nonzero)
    {x : X.V} (hx : x ≠ 0)
    (hk : ∀ k : A.native.K, X.act k.val⁻¹ x = P.sourceCharacter k • x) :
    b.B x (Vacuum.vector P.dim) ≠ 0 := by
  refine fun hn ↦ hx (b.separates hb sx ?_)
  let B : X.V →ₗ[ℂ] Model P.dim →ₗ[ℂ] Y.V := b.B
  let D := LinearMap.ker (B x)
  have hd : D = ⊤ := by
    apply P.vacuum_spans.1 D (b.ker_closed x) hn
    · intro k w
      have ha : B x (P.compactSource k w) = B (X.act k.val⁻¹ x) w := b.source_act k.val x w
      change B x (P.compactSource k w - P.sourceCharacter k • w) = 0
      rw [map_sub,ha,hk,map_smul,map_smul,LinearMap.smul_apply,sub_self]
    intro g w hw
    have ha : B x (P.targetOperators g w) = Y.act g (B x w) := b.target_act g x w
    change B x (P.targetOperators g w) = 0
    rw [ha,show B x w = 0 from hw,map_zero]
  have ht (w : Model P.dim) : B x w = 0 := show w ∈ D from hd.symm ▸ Submodule.mem_top
  exact ht

include m in
theorem HasVacuumType.detects (sx : X.Simple) (b : P.smoothPair.Joint X Y)
    (hb : b.Nonzero) : ∃ x, b.B x (Vacuum.vector P.dim) ≠ 0 := by
  obtain ⟨x,hx,hk⟩ := m
  exact ⟨x,vacuum_test (P := P) (X := X) (Y := Y) sx b hb hx hk⟩

include m in
theorem HasVacuumType.multiplicity (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (hy : SmoothModerate S (operators Y)) (sy : Y.Simple)
    (b a : P.smoothPair.Joint X Y) (hb : b.Nonzero) :
    ∃ c : ℂ, ∀ x w, a.B x w = c • b.B x w := by
  obtain ⟨C,hc,he⟩ := P.vacuum_column
  exact b.bottom_multiplicity a (hc.smooth.1 X hx) (hc.smooth.2 Y hy)
    sx sy hb (show ∃ x, b.B x C.v ≠ 0 by rw [he]; exact m.detects sx b hb)

include m in
theorem HasVacuumType.targets (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (hy : SmoothModerate S (operators Y)) (hz : SmoothModerate S (operators Z))
    (b : P.smoothPair.Joint X Y) (a : P.smoothPair.Joint X Z)
    (hb : b.Nonzero) (ha : a.Nonzero) :
    ∃ R : Relation Y Z, ∀ x w, (b.B x w,a.B x w) ∈ R.space := by
  obtain ⟨C,hc,he⟩ := P.vacuum_column
  obtain ⟨R,hR⟩ := b.bottom_target a (hc.smooth.1 X hx) (hc.smooth.2 Y hy)
    (hc.smooth.2 Z hz) sx hb ha (show ∃ x, b.B x C.v ≠ 0 by rw [he]; exact m.detects sx b hb)
  exact ⟨R,fun x w ↦ hR.symm ▸ b.mem_pairedImage a x w⟩

include m in
theorem HasVacuumType.sources (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (hu : CasselmanWallach P.source (operators U))
    (hy : SmoothModerate S (operators Y)) (sy : Y.Simple)
    (b : P.smoothPair.Joint X Y) (a : P.smoothPair.Joint U Y)
    (hb : b.Nonzero) (ha : a.Nonzero) :
    ∃ R : Relation X U, ∀ x u, (x,u) ∈ R.space ↔ b.B x = a.B u := by
  obtain ⟨C,hc,he⟩ := P.vacuum_column
  obtain ⟨x,u,hn,hu'⟩ := b.bottom_agreement a (hc.smooth.1 X hx) (hc.smooth.1 U hu)
    (hc.smooth.2 Y hy) sy hb ha (show ∃ x, b.B x C.v ≠ 0 by rw [he]; exact m.detects sx b hb)
  exact b.source_equalizer a hn hu'

include m in
theorem HasVacuumType.finite_source [FiniteDimensional ℂ X.V]
    (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
    (hu : CasselmanWallach P.source (operators U)) (su : U.Simple)
    (hy : SmoothModerate S (operators Y)) (sy : Y.Simple)
    (b : P.smoothPair.Joint X Y) (a : P.smoothPair.Joint U Y)
    (hb : b.Nonzero) (ha : a.Nonzero) :
    ∃ e : X.V ≃L[ℂ] U.V, (∀ g x, e (X.act g x) = U.act g (e x)) ∧
      ∀ x w, a.B (e x) w = b.B x w := by
  obtain ⟨R,hR⟩ := m.sources hx sx hu hy sy b a hb ha
  obtain ⟨e,he,h⟩ := R.isomorphic_finite sx su
  exact ⟨e,he,fun x w ↦ LinearMap.congr_fun ((hR _ _).mp (h x)).symm w⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
