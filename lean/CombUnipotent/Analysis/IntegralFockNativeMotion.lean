import CombUnipotent.Analysis.IntegralFockSplit

/-! # Constructing the projective pair and its scalar criterion for the native groups -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic

universe w

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  {V W : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {M : C.MatrixModel K} {N : D.MatrixModel L}
  {a s : Signature} (X : Extension G M a) (Y : Extension H N s) {l : ℕ}
  [IsTopologicalGroup K] (e : a.copies = s.copies) {h : C.IsHoweDual D}

def motion (e : a.copies = s.copies) (F : Symplectic.Adapted (C.howeSpace D h) l) :
    DualMotion X.defining Y.defining l where
  howe := h
  basis := F
  first := firstAction (D := X) (X := passive Y.matched) Y.matched e F
  last := lastAction (D := Y) (X := passive X.matched) X.matched e.symm F
  src g x z := (Canonical.Action.sym _ _ _).trans
    (F.canonical_point (pair h (X.defining.data.rep g) 1) rfl x z)
  tgt b x z := (Canonical.Action.sym _ _ _).trans
    (F.canonical_point (pair h 1 (Y.defining.data.rep b)) rfl x z)

omit [IsTopologicalGroup K] in
theorem defining_surj : Function.Surjective X.defining.data.rep :=
  M.rep.surjective.comp X.cover.onto

theorem motion_exists (hd : s.kind = a.kind.dual) :
    ∃ l, Nonempty (DualMotion X.defining Y.defining l) := by
  have h := matched_dual Y.matched X.matched (.inl hd)
  obtain ⟨l,⟨F⟩⟩ := matched_adapted X.matched Y.matched h
  exact ⟨l,⟨X.motion Y (dual_copies hd) F⟩⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
