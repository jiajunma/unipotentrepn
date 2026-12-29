import CombUnipotent.Orbit.Eigenflag.CartanFlags
import CombUnipotent.Orbit.Eigenflag.GradedColumns

/-! # Scalar action when one primitive sign is missing -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

/-- The signed criterion is expressed using the actual primitive
pieces of the kernel filtration. Index zero is the row of length one. -/
def split_sign (C : ClassicalSpace V) (T : Module.End ℂ V) (j : ℕ) : Prop :=
  (finrank ℂ (C.kernelEndPiece T j 1),finrank ℂ (C.kernelEndPiece T j (-1))) = (1,1)

theorem grade_absent (C : ClassicalSpace V) (T : Module.End ℂ V) (j : ℕ) (a : ℂ) :
    finrank ℂ (C.kernelEndPiece T j a) = 0 ↔ C.kernelEnd T j a ≤ level T (j+1) := by
  have hd := C.kernelEndPiece_add_finrank T j a
  have hle := C.kernelEnd_succ_le T j a
  constructor
  · intro hz x hx
    rw [← Submodule.eq_of_le_of_finrank_eq hle (by omega)] at hx
    exact (graded_end.mp hx).1
  · intro h
    have he : C.kernelEnd T j a = C.kernelEnd T (j+1) a :=
      le_antisymm (fun _ hx ↦ graded_end.mpr ⟨h hx,(graded_end.mp hx).2⟩) hle
    have hf := congrArg (fun Q : Submodule ℂ V ↦ finrank ℂ Q) he
    omega

/-- An absent sign forces every intermediate plane to be invariant. -/
theorem cartan_scalar (ht : T ∈ C.p) (h : PairSpace C T j P)
    {a : ℂ} (ha : a*a = 1) (hz : finrank ℂ (C.kernelEndPiece T j a) = 0) :
    P.map C.L = P := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ (cartan_dim C P)
  rw [cartan_image]
  rintro _ ⟨x,hx,rfl⟩
  have he := h.lower ((grade_absent C T j a).mp hz (end_project ht ha (h.upper hx)))
  have hn : a ≠ 0 := by intro e; simp [e] at ha
  rw [← P.smul_mem_iff hn]
  simpa only [add_sub_cancel_left] using P.sub_mem he hx

theorem split_of_moved (ht : T ∈ C.p) (h : PairSpace C T j P)
    (hd : column T j = column T (j+1) + 2) (hm : P.map C.L ≠ P) :
    split_sign C T j := by
  have hp : finrank ℂ (C.kernelEndPiece T j 1) ≠ 0 :=
    fun hz ↦ hm (cartan_scalar ht h (by norm_num) hz)
  have hn : finrank ℂ (C.kernelEndPiece T j (-1)) ≠ 0 :=
    fun hz ↦ hm (cartan_scalar ht h (by norm_num) hz)
  have hs := gap_grades ht hd
  rw [split_sign,Prod.mk.injEq]
  omega

end BMSZ.Orbit.Eigenflag
