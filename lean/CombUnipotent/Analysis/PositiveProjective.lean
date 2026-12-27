import CombUnipotent.Analysis.PositivePassive

/-! # Strong projective oscillator families for the two auxiliary restrictions -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace CompactFrame
open scoped InnerProductSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}
  {l : ℕ}
open Polar.Lie RootDensity

variable {G : Type*} [Group G] [TopologicalSpace G] {h : C.IsHoweDual D}
  (F : Symplectic.Adapted (C.howeSpace D h) l)
  {m n c z z' : ℕ}

omit [FiniteDimensional ℂ W] in
theorem action_sign (h : C.IsHoweDual D) : (C.howeSpace D h).d = -1 := rfl

def projective (p : G →* C.realGroup) (q : G →* D.realGroup)
    (t : G → Analysis.Coord m) (r : G → Analysis.Coord n)
    (ht : ∀ g, Nonempty (Factor (p g) c z (t g)))
    (hr : ∀ g, Nonempty (Factor (q g) c z' (r g)))
    (hc : ∀ x, Continuous (fun g ↦ F.act (pair h (p g) (q g)) x)) :
    Canonical.Action G l where
  e g := F.canonical (pair h (p g) (q g)) (action_sign h)
  one x := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    rw [F.canonical_read,map_one,map_one]
    exact congrArg (read l) (F.injective ((F.act_vec _ x).trans rfl))
  mul g k x := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    rw [F.canonical_read,F.canonical_read,F.canonical_read,map_mul,map_mul,pair_mul,F.act_mul]
  cont x := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    simp only [F.canonical_read]
    exact (read l).continuous.comp (hc x)
  positive g := pair_positive_lift F (ht g).some (hr g).some

end BMSZ.Analysis.Symplectic

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {A : ClassicalSpace V} {M : A.MatrixModel H} {a s : Signature}
  {D : Extension G M a}
  {X : Defining s (fun _ : Unit ↦ 0)} {l : ℕ}

def firstAction [IsTopologicalGroup H] (hX : Polar.Lie.Matched X.space s)
    (e : a.copies = s.copies) {h : D.defining.space.IsHoweDual X.space}
    (F : Symplectic.Adapted (D.defining.space.howeSpace X.space h) l) : Canonical.Action G l :=
  Symplectic.projective F D.defining.data.rep 1 D.coord (fun _ ↦ (0 : Coord s.rank))
    (z' := s.zeroWeights) D.defining.data.factor (fun _ ↦ by rw [e]; exact passive_factor hX)
    (fun x ↦ (F.first_continuous D.native x).comp D.cover.cont)

def lastAction (hX : Polar.Lie.Matched X.space s)
    (e : a.copies = s.copies) {h : X.space.IsHoweDual D.defining.space}
    (F : Symplectic.Adapted (X.space.howeSpace D.defining.space h) l) : Canonical.Action G l :=
  Symplectic.projective F 1 D.defining.data.rep (fun _ ↦ (0 : Coord s.rank)) D.coord
    (c := a.copies) (z := s.zeroWeights)
    (fun _ ↦ by rw [e]; exact passive_factor hX) D.defining.data.factor
    (fun x ↦ (F.last_continuous D.native x).comp D.cover.cont)

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
