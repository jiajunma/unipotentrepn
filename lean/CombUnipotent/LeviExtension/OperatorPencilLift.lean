import CombUnipotent.LeviExtension.OperatorPencilRepresentation
import CombUnipotent.LeviExtension.OperatorPencilEvaluate
import CombUnipotent.LeviExtension.PencilSectionLift
import CombUnipotent.LeviExtension.PencilEvaluationFinite
import CombUnipotent.LeviExtension.PencilEvaluationPoint

/-! # Lift the locally realized two-action pencil to simultaneous geometric characters with its given nonzero time -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {G H U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {C : Subalgebra ℂ (H → ℂ)}
    (T : G → U →ₗ[ℂ] U) (S : H → W →ₗ[ℂ] W) (j : W →ₗ[ℂ] U) (a : U) (v : W)
    {E σ Ω : Type} [AddCommGroup E] [Module ℂ E] [Finite σ] [FiniteDimensional ℂ U]
    [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C]
    (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → Ω) (X : Ω ⊗[ℂ] U) (F : E → U)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Lift the locally realized two-action pencil to simultaneous geometric characters with its given nonzero time. -/
theorem operator_pencil_lift
    (hT : ∀ u : U, (fun g : G ↦ T g u) ∈ regular A U)
    (hv : (fun h : H ↦ S h v) ∈ regular C W)
    (hx : local_point x) (t : σ) (ht : x t ≠ 0)
    (hF : ∀ l : Dual ℂ U, rational_value e x (fun y ↦ l (F y)) (read l X))
    (hl : near_zero e (fun y ↦ e y t ≠ 0 →
      ∃ (g : G) (h : H), F y = T g (e y t • a + j (S h v)))) :
    ∃ (χ : A →ₐ[ℂ] Ω) (ξ : C →ₐ[ℂ] Ω),
      X = regularOperator (regularPointMap χ U) T
        (x t • ((1 : Ω) ⊗ₜ[ℂ] a) +
          j.lTensor Ω (regularOperator (regularPointMap ξ W) S ((1 : Ω) ⊗ₜ[ℂ] v))) := by
  let B := Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C)
  letI : Algebra.FiniteType ℂ B :=
    pencil_evaluation_finite (A := ↥A) (C := ↥C)
  let i : A →ₐ[ℂ] B :=
    (Algebra.TensorProduct.includeRight :
        (A ⊗[ℂ] C) →ₐ[ℂ] (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C))).comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] (A ⊗[ℂ] C))
  let p : C →ₐ[ℂ] B :=
    (Algebra.TensorProduct.includeRight :
        (A ⊗[ℂ] C) →ₐ[ℂ] (Polynomial ℂ ⊗[ℂ] (A ⊗[ℂ] C))).comp
      (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] (A ⊗[ℂ] C))
  let s : B := (Polynomial.X : Polynomial ℂ) ⊗ₜ[ℂ] (1 : A ⊗[ℂ] C)
  obtain ⟨D, hD⟩ := operator_pencil_representation T S j a v i p s
  have hlocal : near_zero e (fun y ↦ e y t ≠ 0 →
      ∃ z : B →ₐ[ℂ] ℂ, z s = e y t ∧
        z.toLinearMap.rTensor U D = (1 : ℂ) ⊗ₜ[ℂ] F y) := by
    refine hl.mono ?_
    intro y hy hne
    obtain ⟨g, h, hfy⟩ := hy hne
    obtain ⟨z, hzs, hzi, hzp⟩ :=
      pencil_evaluation_point
        ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val)
        ((Pi.evalAlgHom ℂ (fun _ : H ↦ ℂ) h).comp C.val)
        (e y t)
    have hzs' : z s = e y t := hzs
    have hzi' : z.comp i =
        (Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) g).comp A.val := hzi
    have hzp' : z.comp p =
        (Pi.evalAlgHom ℂ (fun _ : H ↦ ℂ) h).comp C.val := hzp
    refine ⟨z, hzs', ?_⟩
    rw [hD z, hzs', hzi', hzp']
    rw [operator_pencil_evaluate (T := T) (S := S) (j := j) (a := a) (v := v)
      (g := g) (h := h) (hT := hT) (hv := hv) (z := e y t), ← hfy]
  obtain ⟨w, hwt, hwD⟩ :=
    pencil_section_lift e x X D F s hx t ht hF hlocal
  refine ⟨w.comp i, w.comp p, ?_⟩
  rw [← hwD, hD w, hwt]

end BMSZ.Theory.LeviExtension.CompactBase
