import CombUnipotent.Cayley.RowAction

/-! # Equation (9.16) uses the determinants of the actual graded Hom spaces -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind} (hs : RowType C s 0) {n : ℕ} {z : ℂ}

theorem stable_piece (b : group t) :
    PolarOrbit.Stable (decomposition t hs b n).val (Graded t hs n z) := by
  let D := row t hs n
  have hg := (D.mem_complexK.mp (decomposition t hs b n).prop).2
  intro f hf
  rw [mem_eigenspace_iff,hg,mem_eigenspace_iff.mp hf,map_smul]

theorem equivariant (b : group t) (hz : z*z = 1) (f : Graded t hs n z) :
    toEndEquiv t hs n hz ((stable_piece hs b).auto f) =
      (polar (sectionMap t b)).primitive n z (toEndEquiv t hs n hz f) := by
  let U := C.kernelEnd t.X n z
  let Q := (C.kernelEnd t.X (n+1) z).comap U.subtype
  let q := polar (sectionMap t b)
  let f' := (stable_piece (n := n) (z := z) hs b).auto f
  change Q.mkQ ⟨endpoint t n f'.val,end_mem hs f'⟩ =
    Q.mkQ ((q.stable_end n z).auto ⟨endpoint t n f.val,end_mem hs f⟩)
  apply congrArg Q.mkQ
  apply Subtype.ext
  exact component hs b n f.val (tip n)

theorem graded_det (b : group t) (n : ℕ) (hz : z*z = 1) :
    PolarOrbit.row C t.X b.val n z =
      PolarOrbit.gradeDet (row t hs n) (decomposition t hs b n).val (grade t hs n z) := by
  have h := stable_piece (t := t) (n := n) (z := z) hs b
  rw [PolarOrbit.gradeDet,h.det]
  have q := polar (sectionMap t b)
  exact q.det_primitive n z |>.symm.trans
    (PolarOrbit.det_intertwine (V := ↥(Graded t hs n z)) (W := C.kernelEndPiece t.X n z)
      h.auto.toLinearMap (q.primitive n z) (toEndEquiv t hs n hz)
      (equivariant (n := n) hs b hz)).symm

theorem row_character (a : Central t) (n : ℕ) (hz : z*z = 1) :
    PolarOrbit.row C t.X a.val n z =
      PolarOrbit.gradeDet (row t hs n) (decomposition t hs (projection t a) n).val
        (grade t hs n z) :=
  (row_factors a n z).trans (graded_det hs _ n hz)

theorem orthogonal_character (a : Central t) (hd : (row t hs n).d = 1) (hz : z*z = 1) :
    PolarOrbit.row C t.X a.val n z =
      PolarOrbit.gradeDet (row t hs n) (decomposition t hs (projection t a) n).val z := by
  rw [row_character hs a n hz,grade_same hs hd]

end Levi

end BMSZ.Cayley
