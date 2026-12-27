import CombUnipotent.Analysis.SphericalRootsFrame

/-! # First-order root paths in the defining matrix algebra suffice -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology Polar.Tangent

variable {R : Signature} {n m : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}

namespace Realization
variable (V : Realization A T)

def rep := T.ρ.comp V.proj

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem inv_derivative {f : X → G} {D : X →L[ℝ] B} (hf : f 0 = 1)
    (hd : HasStrictFDerivAt (V.rep ∘ f) D 0) :
    HasStrictFDerivAt (fun x ↦ V.rep (f x)⁻¹) (-D) 0 := by
  have := FiniteDimensional.completeSpace ℝ B
  have hi := hasStrictFDerivAt_ringInverse (𝕜 := ℝ) (1 : Bˣ)
  rw [show ((1:Bˣ) : B) = (V.rep ∘ f) 0 by rw [Function.comp_apply,hf,map_one]; rfl] at hi
  have he : (fun x ↦ V.rep (f x)⁻¹) = fun x ↦ Ring.inverse ((V.rep ∘ f) x) :=
    funext fun x ↦ (Ring.inverse_unit (V.rep.toHomUnits (f x))).symm
  rw [he]
  apply (hi.comp (f := V.rep ∘ f) 0 hd).congr_fderiv
  ext x
  simp [ContinuousLinearMap.mulLeftRight_apply]

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem derivative (o : Order R n) {f : X → G} {D : X →L[ℝ] B} (hf : f 0 = 1)
    (hd : HasStrictFDerivAt (V.rep ∘ f) D 0) :
    HasStrictFDerivAt (V.y o ∘ f)
      ((project o).comp (T.read.comp (D - (-D)))) 0 := by
  have h := (project o).comp_hasStrictFDerivAt
    (T.read.comp_hasStrictFDerivAt (hd.sub (V.inv_derivative hf hd)))
  have he : V.y o ∘ f =
      (project o) ∘ T.read ∘ ((V.rep ∘ f) - (fun x ↦ V.rep (f x)⁻¹)) := by
    ext x i
    simp only [y,z,Frame.chart,rep,Function.comp_apply,MonoidHom.comp_apply,
      Pi.sub_apply,map_inv]
  rw [he]
  exact h

omit [IsTopologicalGroup G] [IsTopologicalGroup H] [FiniteDimensional ℝ B] in
theorem pair_derivative {f : X → G} {D : X →L[ℝ] B}
    (hd : HasStrictFDerivAt (V.rep ∘ f) D 0) :
    ∃ D' : X × X →L[ℝ] B, HasStrictFDerivAt (V.rep ∘ (fun p : X × X ↦ f p.1 * f p.2)) D' 0 := by
  have hx := hd.comp (f := Prod.fst) (0 : X × X) hasStrictFDerivAt_fst
  have hy := hd.comp (f := Prod.snd) (0 : X × X) hasStrictFDerivAt_snd
  have h := hx.mul' hy
  have he : V.rep ∘ (fun p : X × X ↦ f p.1 * f p.2) =
      (fun p : X × X ↦ V.rep (f p.1)) * (fun p : X × X ↦ V.rep (f p.2)) :=
    funext fun p ↦ map_mul _ _ _
  rw [he]
  exact ⟨_,h⟩

end Realization

structure RootPath (V : Realization A T) (o : Order R n) where
  u : Coord n → G
  cont : Continuous u
  zero : u 0 = 1
  scale : ∀ t x, (A.a t)⁻¹ * u x * A.a t = u (dilate (w o t) x)
  D : Coord n →L[ℝ] B
  deriv : HasStrictFDerivAt (V.rep ∘ u) D 0
  basis : Coord n ≃L[ℝ] Coord n
  frame : ∀ x i, T.read (D x) (.inl (.inl (.inr (o i)))) = basis x i

namespace RootPath
variable {V : Realization A T} (U : RootPath V o)

def observable : Observable A o where
  u := U.u
  cont := U.cont
  zero := U.zero
  scale := U.scale
  y := U.basis.symm ∘ V.y o
  continuous := U.basis.symm.continuous.comp ((Realization.project o).continuous.comp V.cont)
  sep := fun _ hx _ hy he ↦ V.sep o hx hy (U.basis.symm.injective he)
  frame := by
    apply (U.basis.symm.toContinuousLinearMap.comp_hasStrictFDerivAt
      (V.derivative o U.zero U.deriv)).congr_fderiv
    apply ContinuousLinearMap.ext
    intro x
    apply U.basis.injective
    rw [ContinuousLinearMap.comp_apply]
    change U.basis (U.basis.symm _) = U.basis x
    rw [U.basis.apply_symm_apply]
    ext i
    change (2:ℝ)⁻¹ * (T.read (U.D x - -U.D x)) (.inl (.inl (.inr (o i)))) = U.basis x i
    rw [map_sub,map_neg,Pi.sub_apply,Pi.neg_apply,U.frame]
    ring
  pair := by
    obtain ⟨D,hD⟩ := V.pair_derivative U.deriv
    exact ⟨_,U.basis.symm.toContinuousLinearMap.comp_hasStrictFDerivAt
      (V.derivative o (f := fun p : Coord n × Coord n ↦ U.u p.1 * U.u p.2)
      (by simp only [Prod.fst_zero,Prod.snd_zero,U.zero,mul_one]) hD)⟩

def chart (h : Monotone (w o (height R))) := U.observable.germ.chart h

end RootPath
end BMSZ.Analysis.Positive.ClassicalRoots
