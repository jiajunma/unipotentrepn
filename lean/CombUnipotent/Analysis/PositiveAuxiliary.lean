import CombUnipotent.Analysis.PositiveProjective

/-! # Existence of both comparison factors on a compact extension -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity ActualExtension

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A : ClassicalSpace V} {M : A.MatrixModel H} {a s x y : Signature}
  (D : Extension G M a)

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

def above (p : Cover L G) : Extension L M a where
  native := D.native
  matched := D.matched
  cover := {
    proj := D.cover.proj.comp p.proj
    cont := D.cover.cont.comp p.cont
    onto := D.cover.onto.comp p.onto
    openMap := D.cover.openMap.comp p.openMap
    compact := p.proper.isCompact_preimage D.cover.compact }

theorem copies {x y : Signature} (h : x.kind.mult = y.kind.mult) : x.copies = y.copies := by
  have he : (x.copies : ℝ) = (y.copies : ℝ) := by rw [x.copies_eq,y.copies_eq,h]
  exact_mod_cast he

theorem kind_dual {s a : Kind} (h : s.dual = a) : s = a.dual := by
  rw [← h]; cases s <;> rfl

variable [IsTopologicalGroup H] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- A single two-circle extension is sufficient even when neither auxiliary
normalized oscillator gives an honest action downstairs. -/
theorem auxiliary (P : Pieces s a x y) :
    ∃ (m : Multiplier G (Circle × Circle)) (b c : ℕ)
      (X : Symplectic.Defining.{0} (Symplectic.oppositeSignature x) (fun _ : Unit ↦ 0))
      (Y : Symplectic.Defining.{0} y (fun _ : Unit ↦ 0))
      (B : Oscillator (m.Total × Unit) b) (C : Oscillator (Unit × m.Total) c),
      Nonempty (Symplectic.DualPair (D.above m.cover).defining X B) ∧
      Nonempty (Symplectic.DualPair Y (D.above m.cover).defining C) ∧
      Polar.Lie.Matched X.space (Symplectic.oppositeSignature x) ∧ Polar.Lie.Matched Y.space y := by
  obtain ⟨X,hX⟩ := Symplectic.passive_exists (Symplectic.oppositeSignature x)
  obtain ⟨Y,hY⟩ := Symplectic.passive_exists y
  have ha : Polar.Lie.Matched D.defining.space a := D.matched
  have hx := Symplectic.matched_dual hX ha (Or.inl (kind_dual P.kinds.1))
  have hy := (Symplectic.matched_dual hY ha (Or.inr (kind_dual P.kinds.2))).symm
  obtain ⟨b,⟨F⟩⟩ := Symplectic.matched_adapted ha hX hx
  obtain ⟨c,⟨J⟩⟩ := Symplectic.matched_adapted hY ha hy
  have hx' : a.copies = (Symplectic.oppositeSignature x).copies :=
    copies (mults P).1.symm
  let U := firstAction (D := D) (X := X) hX hx' F
  let W := lastAction (D := D) (X := Y) hY (copies (mults P).2.symm) J
  let m := U.double W
  let B := (U.firstLift W).pull (MonoidHom.fst m.Total Unit) continuous_fst
  let C := (U.lastLift W).pull (MonoidHom.snd Unit m.Total) continuous_snd
  refine ⟨m,b,c,X,Y,B,C,⟨⟨hx,F,?_⟩⟩,⟨⟨hy,J,?_⟩⟩,hX,hY⟩
  · rintro ⟨g,⟨⟩⟩ z t
    have he : X.data.rep () = 1 := X.data.rep.map_one
    simp only [he]
    exact (U.firstLift_sym W g _).trans (F.canonical_point _ rfl z t)
  · rintro ⟨⟨⟩,g⟩ z t
    have he : Y.data.rep () = 1 := Y.data.rep.map_one
    simp only [he]
    exact (U.lastLift_sym W g _).trans (J.canonical_point _ rfl z t)

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
