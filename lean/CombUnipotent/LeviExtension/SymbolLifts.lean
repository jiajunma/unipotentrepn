import CombUnipotent.LeviExtension.SymbolPoint
import CombUnipotent.LeviExtension.LiftOrbits
import CombUnipotent.LeviExtension.AxisPoint

/-! # One finite lifting set for the entire symbol fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module

variable {Y Z : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
  [IsScalarTower ℂ Plane Y] [AddCommGroup Z] [Module ℂ Z] (D : Z →ₗ[ℂ] End Plane Y)


/-- Pull a finite spanning set back through the quotient, then replace
its representatives by finitely many available homogeneous vectors. -/
theorem finite_point_lifts (Ω : Set Y) (hw : Submodule.span ℂ Ω = ⊤)
    (h : Module.Finite (part D) (symbolPoint D)) :
    ∃ T : Finset Y, (T : Set Y) ⊆ Ω ∧
      ∀ x : Y, ∃ y ∈ enlarge ⊥ D T, (relations D).mkQ y = (relations D).mkQ x := by
  classical
  let q := (relations D).mkQ
  obtain ⟨B,hB⟩ := h.fg_top
  choose f hf using (relations D).mkQ_surjective
  have hB' : (B.image f : Set Y) ⊆ Submodule.span ℂ Ω := by
    rw [hw]
    exact fun _ _ ↦ Submodule.mem_top
  obtain ⟨T,ht,hT⟩ := Submodule.subset_span_finite_of_subset_span hB'
  let P := overPart D (enlarged_stable (A := ⊥) (D := D) (T := T))
  have hp : Submodule.span ℂ (T : Set Y) ≤ (enlarge ⊥ D T).restrictScalars ℂ :=
    Submodule.span_le.mpr lifts_mem
  have hm : ⊤ ≤ P.map q := by
    rw [← hB]
    apply Submodule.span_le.mpr
    exact fun b hb ↦ ⟨f b,hp (hT (Finset.mem_image_of_mem f hb)),hf b⟩
  exact ⟨T,ht,fun x ↦ hm (show q x ∈ ⊤ from Submodule.mem_top)⟩

theorem point_blocks {A : Submodule Plane Y}
    (h : ∀ x : Y, ∃ y ∈ A, (relations D).mkQ y = (relations D).mkQ x)
    {ι : Type} (π : Y →ₗ[Plane] (ι → Plane)) (hp : Function.Surjective π) :
    FullAt ![0,1] (A.map π) := by
  intro w
  obtain ⟨x,hx⟩ := hp (fun i ↦ MvPolynomial.C (w i))
  obtain ⟨y,hy,he⟩ := h x
  refine ⟨π y,⟨y,hy,rfl⟩,?_⟩
  funext i
  rw [point_eval D π he,hx,MvPolynomial.eval_C]

end BMSZ.Theory.LeviExtension.CompactLift
