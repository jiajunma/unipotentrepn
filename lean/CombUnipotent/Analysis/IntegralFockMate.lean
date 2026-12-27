import CombUnipotent.Analysis.IntegralFockDeform

/-! # Trivial multipliers in the presence of a balanced mate -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic

universe w

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  {V W : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {M : C.MatrixModel K} {N : D.MatrixModel L}
  {a s : Signature} {X : Extension G M a} {Y : Extension H N s} {l : ℕ}
  (R : DualMotion X.defining Y.defining l)

theorem first_trivial [IsTopologicalGroup K] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] (hf : (X.cover.proj.ker : Set G).Finite) (h : s.p = s.q) :
    ∃ u : R.first.Split, ∀ g, u.z g = 1 := by
  obtain ⟨B⟩ := SignedIsometry.opposite (C := D) (by rw [Y.matched.signature]; exact h)
  let A := (SignedIsometry.identity C).motion B R.howe (one_mul _)
  refine A.trivial_split R.basis R.first (fun g ↦ pair R.howe (X.defining.data.rep g) 1)
    (fun _ _ ↦ rfl) R.src ?_
  intro g
  obtain ⟨p,hp,he,hk⟩ := X.to_compact hf g
  exact ⟨p,hp,he,R.first_unitary _ hk⟩

theorem last_trivial [IsTopologicalGroup L] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] (hf : (Y.cover.proj.ker : Set H).Finite) (h : a.p = a.q) :
    ∃ v : R.last.Split, ∀ g, v.z g = 1 := by
  obtain ⟨A⟩ := SignedIsometry.opposite (C := C) (by rw [X.matched.signature]; exact h)
  let B : SignedIsometry D (- -1) := ⟨LinearEquiv.refl _ _,fun _ ↦ rfl,
    fun x ↦ by simp,fun x y ↦ by simp⟩
  let T := A.motion B R.howe (by simp)
  refine T.trivial_split R.basis R.last (fun g ↦ pair R.howe 1 (Y.defining.data.rep g))
    (fun _ _ ↦ rfl) R.tgt ?_
  intro g
  obtain ⟨p,hp,he,hk⟩ := Y.to_compact hf g
  exact ⟨p,hp,he,R.last_unitary _ hk⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
