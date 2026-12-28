import CombUnipotent.Theory.WavefrontFibreMove

/-! # Orthogonal and symplectic alignment in the codimension one cases -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable {g : V ≃ₗ[ℂ] V}

theorem orthogonal_case (hg : Conjugate C C X Y g)
    (hx : AtLevel C P X 0) (hy : DoubleLevel C Y P 0) (hs : C.ε = 1) :
    Over C P X Y := by
  obtain ⟨_,t,_,ht,hjt,_,hn⟩ := hy.reflecting_vector
  exact reflection hg hx hy ht hn (line_centralizes hs hy.skew
    (show Y t = 0 from ht.1) hjt hn) (fun _ _ ↦ rfl)

theorem symplectic_case (hg : Conjugate C C X Y g)
    (hx : AtLevel C P X 1) (hy : DoubleLevel C Y P 1) (hs : C.ε = -1) :
    Over C P X Y := by
  obtain ⟨_,t,_,ht,hjt,_,hn⟩ := hy.reflecting_vector
  simp only [pow_one] at ht hn
  refine reflection hg hx hy (z := t) (by rwa [pow_one]) (by rwa [pow_one])
    (plane_centralizes hs hy.skew hy.real (show Y (Y t) = 0 from ht.1) hjt hn) ?_
  intro v _
  have hz := hy.skew v (Y t)
  rw [show Y (Y t) = 0 from ht.1,map_zero,add_zero] at hz
  rw [pow_one]
  change planeReflection C (Y t) t (Y v) = _
  rw [planeReflection_apply,hz,mul_zero,zero_div,zero_smul,add_zero]

end BMSZ.Theory.WavefrontRow.Incidence
