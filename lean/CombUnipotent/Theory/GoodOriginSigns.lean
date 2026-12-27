import CombUnipotent.Theory.GoodOriginNormalized

/-! # Restoring the determinant on the negative odd line -/

noncomputable section

namespace BMSZ.Theory.GoodOrigin
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S : Stage} {Y : Smooth S} (u : InductionStep.Line Y)
  (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)

/-- The mark before tensoring by the final determinant. -/
def unsigned (S : Stage) : ILS :=
  if S.sig.kind = .B then
    if S.sig.p = 0 then [(0,1)] else [(1,0)]
  else []

theorem untwisted (h : ∀ g, u.character.val g * u.character.val g = 1) :
    InductionStep.Compatible S.dirs (1 : S.G →* (Y.E →L[ℂ] Y.E)) Y.d := by
  intro r x L
  have e (v : ℝ) : Y.π (S.dirs.curve r v) x = x := by
    rw [action u,show v = v/2 + v/2 by ring,S.add,map_mul,h,one_smul]
  have q := Y.compat r x L
  simp only [e] at q
  exact q

theorem negative {xs : DualPart} (hb : S.sig.kind = .B) (hp : S.sig.p = 0)
    (hc : u.Correct)
    (read : ∀ {X : Smooth S} (v : InductionStep.Line X), Base v →
      (lines d xs).has X.π (generator (unsigned S))) :
    (lines d xs).has Y.π (originCycle S.sig.kind S.signs) := by
  have h : OrthogonalSign S := Or.inl hb
  have hr (k : S.native.K) :
      u.character.val k = Characters.restriction S k 1 1 :=
    (hc.negative hb hp k).trans (Characters.native_det S k).symm
  have he := Characters.quadratic S h u.character.val hr
  let Z : Smooth S := {Y with
    π := 1
    strong := fun _ ↦ continuous_const
    compat := untwisted u he }
  let v : InductionStep.Line Z :=
    ⟨u.coord,UnitaryCharacter.trivial S.G,fun _ x ↦ (one_mul (u.coord x)).symm⟩
  have hv : Base v := ⟨fun hm ↦ False.elim (by simp [hb] at hm),fun _ _ ↦ rfl⟩
  have e : u.character.twist Z.π = Y.π := by
    ext g x
    exact (action u g x).symm
  have a := GoodCharacter.twist d xs h u.character 1 1 hr (read v hv)
  rw [e,pow_one,twist_generator,unsigned,ite_eq_left hb,ite_eq_left hp] at a
  rw [originCycle,ite_eq_left hb,ite_eq_left (show S.signs.1 = 0 from hp)]
  exact a

theorem of_unsigned {xs : DualPart}
    (read : ∀ {X : Smooth S} (v : InductionStep.Line X), Base v →
      (lines d xs).has X.π (generator (unsigned S))) (hc : u.Correct) :
    (lines d xs).has Y.π (originCycle S.sig.kind S.signs) := by
  by_cases e : S.sig.kind = .B ∧ S.sig.p = 0
  · exact negative u d e.1 e.2 hc read
  have a := read u ⟨hc.genuine,fun hm ↦ hc.ordinary hm (fun hb hp ↦ e ⟨hb,hp⟩)⟩
  by_cases hb : S.sig.kind = .B
  · have hp : S.sig.p ≠ 0 := fun hp ↦ e ⟨hb,hp⟩
    rw [originCycle,ite_eq_left hb,ite_eq_right (show S.signs.1 ≠ 0 from hp)]
    simpa only [unsigned,ite_eq_left hb,ite_eq_right hp] using a
  simpa only [unsigned,originCycle,ite_eq_right hb] using a

end BMSZ.Theory.GoodOrigin
