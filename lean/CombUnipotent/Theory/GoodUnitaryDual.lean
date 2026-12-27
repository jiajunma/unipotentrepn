import CombUnipotent.Theory.GoodUnitaryMixed

/-! # Unitarity of the smooth dual in the corrected recursion on p. 92 -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open TypeA UnitaryFock UnitaryLift

variable {G : Type} [Group G] {X Y : Action G}

/-- An antilinear equivalence requires reversing the Hermitian arguments. -/
def conjugateForm (e : Conjugates X Y) (Q : Hermitian X.V) : Hermitian Y.V where
  B x y := Q.B (e.e.symm y) (e.e.symm x)
  add x y z := by rw [map_add,Q.add_right]
  smul a x y := by rw [map_smulₛₗ,Q.smul_right,starRingEnd_apply,starRingEnd_apply,star_star]
  herm x y := Q.herm _ _

theorem conjugate_unitary (e : Conjugates X Y) (h : Unitarizable X) : Unitarizable Y := by
  obtain ⟨Q,hc,hp,hu⟩ := h
  refine ⟨conjugateForm e Q,?_,?_,?_⟩
  · exact hc.comp ((e.inverse.comp continuous_snd).prodMk (e.inverse.comp continuous_fst))
  · intro x _ hx
    exact hp (e.e.symm x) Submodule.mem_top
      (fun he ↦ hx (e.e.symm.injective (he.trans (map_zero _).symm)))
  · intro g x y
    change Q.B (e.e.symm (Y.act g y)) (e.e.symm (Y.act g x)) = _
    rw [e.back,e.back,hu]
    rfl

theorem conjugate_iff (e : Conjugates X Y) : Unitarizable X ↔ Unitarizable Y :=
  ⟨conjugate_unitary e,conjugate_unitary ⟨e.e.symm,e.inverse,e.cont,e.back⟩⟩

variable {C : Data} {g : GroupLabel} {x : C.M.R}

theorem smooth_dual (h : C.Duality) (hs : C.Simple g x)
    (hu : Unitarizable (C.M.rep g x)) :
    C.Simple g (C.M.dual g x) ∧ Unitarizable (C.M.rep g (C.M.dual g x)) :=
  ⟨h.admissible g x hs,conjugate_unitary (h.conjugate g x hs hu).some hu⟩

/-- At every positive stage, the exact representation tensored with
the oscillator is simple and unitarizable. The tower conclusion uses
the good-parity classical theorem in the existing inputs of §12.2. -/
theorem corrected_factor (H : C.Inputs) (t : PUP) (ht : t.shape.colLens ≠ []) :
    let g := t.descend.group
    let y := C.M.dual g (C.M.run true t.descend)
    C.Simple g y ∧ Unitarizable (C.M.rep g y) ∧
      C.M.Full t.group g y ∧ C.M.run true t = C.M.lift t.group g y := by
  have p := C.run H t.descend
  obtain ⟨hs,hu⟩ := smooth_dual H.duality p.simple p.unitary
  exact ⟨hs,hu,(H.completions t ht _).full,C.M.run_step true ht⟩

end BMSZ.Theory.GoodUnitary
