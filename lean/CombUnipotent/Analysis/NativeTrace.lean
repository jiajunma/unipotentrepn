import CombUnipotent.Analysis.NativeGenerators

/-!
# Real axes and complex trace coordinates

Each prescribed derivative can be recovered by a single trace
coordinate. This allows use of polynomial moment symbols for the
algebraic module defined using the real one-parameter subgroups.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger

open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)

theorem trace_surjective : Function.Surjective (traceDirection C) := by
  intro z
  let e := (Fock.pairing C).toDual (pairing_nondegenerate C)
  obtain ⟨u, hu⟩ := (e z).exists_extend (p := C.p)
  exact ⟨u, (congrArg e.symm hu).trans (e.symm_apply_apply z)⟩

theorem coordinates_surjective : Function.Surjective (coefficients C) := by
  intro c
  obtain ⟨u, hu⟩ := trace_surjective C ((vectors C).equivFun.symm c)
  refine ⟨u, ?_⟩
  change (vectors C).equivFun (traceDirection C u) = c
  rw [hu, LinearEquiv.apply_symm_apply]

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger

namespace BMSZ.Analysis.SectionTen.Moment

open Fock Fock.Schrodinger

variable {E G I V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup V] [Module ℂ V] [Fintype I] {P : Paths V G I}
  {π : G → E →L[ℂ] E} (D : Differential P π)

theorem Differential.axis_of_coordinate (h : Function.Surjective P.coeff) (i : I) :
    ∃ u, D.act u = D.atLine i := by
  classical
  obtain ⟨u, hu⟩ := h (fun j ↦ if j = i then 1 else 0)
  refine ⟨u, ?_⟩
  simp [Differential.act, hu]

theorem Differential.invariant_iff (h : Function.Surjective P.coeff) (S : Submodule ℂ E) :
    InvariantUnder D.act S ↔ InvariantUnder D.atLine S := by
  constructor
  · intro hs i x hx
    obtain ⟨u, hu⟩ := D.axis_of_coordinate h i
    rw [← hu]
    exact hs u x hx
  intro hs u x hx
  rw [Differential.act_apply]
  exact S.sum_mem fun j _ ↦ S.smul_mem _ (hs j x hx)

end BMSZ.Analysis.SectionTen.Moment
