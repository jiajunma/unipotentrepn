import CombUnipotent.Orbit.Eigenflag.TopFlags
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # The normalized Cartan involution on the kernel filtration -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

omit [FiniteDimensional ℂ V] in
/-- The complex plane sees the normalized involution and the original
Cartan operator in the same way, even in the imaginary-phase rows. -/
theorem cartan_image (C : ClassicalSpace V) (P : Submodule ℂ V) :
    P.map C.L = P.map C.S := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [C.L_eq_phase_S]
    exact (P.map C.S).smul_mem _ ⟨x,hx,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [← (P.map C.L).smul_mem_iff C.phase_ne_zero,← C.L_eq_phase_S]
    exact ⟨x,hx,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem cartan_square (C : ClassicalSpace V) (P : Submodule ℂ V) :
    (P.map C.L).map C.L = P := by
  rw [cartan_image,cartan_image,← Submodule.map_comp,
    show C.S.comp C.S = LinearMap.id from LinearMap.ext C.S_sq, Submodule.map_id]

omit [FiniteDimensional ℂ V] in
theorem graded_level (ht : T ∈ C.p) {x : V} (hx : x ∈ level T j) :
    C.S x ∈ level T j := by
  refine ⟨mem_ker.mpr ?_,?_⟩
  · have h := ht.2 x
    rw [mem_ker.mp hx.1,map_zero,eq_comm,neg_eq_zero] at h
    exact h
  · obtain ⟨y,hy⟩ := hx.2
    exact ⟨(-1:ℂ)^j • C.S y,by rw [map_smul,← grade_pow ht,hy]⟩

omit [FiniteDimensional ℂ V] in
/-- On the level pairing the sign from the form must be multiplied
by the sign of commuting the grading past the power of the matrix. -/
theorem gap_multiplier (ht : T ∈ C.p) (j : ℕ) (x y : V) :
    gap_form C T j (C.S x) (C.S y) = C.d * (-1)^j * gap_form C T j x y := by
  change C.B ((T^j) (C.S x)) (C.S y) = C.d * (-1)^j * C.B ((T^j) x) y
  have h := grade_pow ht j (C.S x)
  rw [C.S_sq] at h
  rw [← C.S_sq ((T^j) (C.S x)),h,map_smul,BilinForm.smul_left,C.B_S,mul_left_comm,mul_assoc]

end BMSZ.Orbit.Eigenflag
