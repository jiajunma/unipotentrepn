import CombUnipotent.Orbit.ComplexExistence
import CombUnipotent.Orbit.NilpotentOrbit
import CombUnipotent.Orbit.NeutralTriple

/-!
# Skew triples from signed strings

Place the given column lengths in an auxiliary real form and carry
all three operators back through a complex isometry intertwining the
raising operators. The real structure plays no role after transport.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open BMSZ.Orbit
open ClassicalSpace SYD BMSZ.Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {C : ClassicalSpace V} {T : Module.End ℂ V}
  {o : Bool} {xs : DualPart}

theorem skew_completion (ht : T ∈ C.g) (hc : HasColumns T xs)
    (he : C.ε = if o then 1 else -1) :
    ∃ H ∈ C.g, ∃ F ∈ C.g,
      (∀ x, T (F x) - F (T x) = H x) ∧
      (∀ x, H (T x) - T (H x) = (2 : ℂ) • T x) ∧
      ∀ x, H (F x) - F (H x) = (-2 : ℂ) • F x := by
  classical
  have hp := hc.partition ht he
  let s : Kind := if o then .D else .C
  have ho : orthogonal s = o := by cases o <;> rfl
  obtain ⟨E, hE, rfl⟩ := (show Partition (orthogonal s) xs by rwa [ho]).signed
    (by cases o <;> rfl)
  let M := RowModel.model s (sig E)
  have hs : RowType M.space s 0 := RowModel.type _ _
  obtain ⟨A, hA⟩ := hE.family hs
  have hx : A.X ∈ A.family.space.g := A.element.skew
  have hcols : HasColumns A.X (cols E) := by
    rw [← congrArg cols hA]
    exact A.element.read_columns A.nilpotent
  have hsign : A.family.space.ε = C.ε := by
    change M.space.ε = C.ε
    rw [hs.sign, ho, he]
  obtain ⟨f, hf, hT⟩ := (nilpotent_isometry hsign hx ht hcols).mpr hc
  have hH : f.conj A.H ∈ C.g :=
    skew_transport (f := f) A.real_H.skew hf
  have hF : f.conj A.F ∈ C.g :=
    skew_transport (f := f) A.real_F.skew hf
  have hconj (Y : Module.End ℂ A.module) (x : A.module) :
      f.conj Y (f x) = f (Y x) := by
    change f (Y (f.symm (f x))) = _
    rw [f.symm_apply_apply]
  have hEF (x : A.module) : A.X (A.F x) - A.F (A.X x) = A.H x :=
    funext fun i ↦ StringSpace.ef (x i)
  have hHE (x : A.module) :
      A.H (A.X x) - A.X (A.H x) = (2 : ℂ) • A.X x :=
    funext fun i ↦ StringSpace.he (x i)
  have hHF (x : A.module) :
      A.H (A.F x) - A.F (A.H x) = (-2 : ℂ) • A.F x :=
    funext fun i ↦ StringSpace.hf (x i)
  refine ⟨f.conj A.H, hH, f.conj A.F, hF, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [hconj, hT, hT, hconj, hconj, ← map_sub, hEF]
  · intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [hT, hconj, hconj, hT, ← map_sub, hHE, map_smul]
  · intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    simp only [hconj, ← map_sub, hHF, map_smul]

end BMSZ.Counting.DualGroup
