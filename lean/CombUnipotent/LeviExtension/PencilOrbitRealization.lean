import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.PencilOrbitIdentity
import CombUnipotent.LeviExtension.PencilOrbitSwap
import CombUnipotent.Analysis.IntegralMarkOrbitClassify

/-! # Realize the pencil by conjugation through the coordinate change -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {X Y : End ℂ V}
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (N : End ℂ W)
    {J : End ℂ V} (z : ℂ) (L : ((U × U) × W) ≃ₗ[ℂ] V) (G : End ℂ ((U × U) × W))

/-- Realize the pencil by conjugation through the coordinate change. -/
theorem pencil_orbit_realization (hx : X ∈ Q.p) (hy : Y ∈ Q.p) (hJ : J ∈ Q.p)
    (h : ∀ (a b : U) (w : W), X (F ((a, b), w)) = F ((a, -b), N w))
    (hj : ∀ (a b : U) (w : W), J (F ((a, b), w)) = F ((a, -b), 0))
    (hz : ∀ (a b : U) (w : W), Y (L ((a, b), w)) = L ((z • a, (-z) • b), N w))
    (hs : ∀ v, Q.S (F v) = F (G v))
    (ht : ∀ v, Q.S (L v) = L (G v)) :
    ∃ i ∈ Q.complexK, i.conj (z • J + (X - J)) = Y := by
  have hA : z • J + (X - J) ∈ Q.p := by
    refine ⟨?_, ?_⟩
    · intro x y
      have hxB := hx.1 x y
      have hJB := hJ.1 x y
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul, smul_eq_mul]
      linear_combination (z - 1) * hJB + hxB
    · intro x
      have hxS := hx.2 x
      have hJS := hJ.2 x
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        map_add, map_sub, map_smul]
      rw [hxS, hJS]
      module
  have hl := pencil_orbit_identity (F := F) (N := N) (z := z) (L := L)
    (h := h) (hj := hj) (hz := hz)
  have hS := pencil_orbit_swap (F := F) (L := L) (G := G)
    (hs := hs) (ht := ht)
  exact pencil_orbit_conjugate (l := F.symm.trans L) (hx := hA) (hy := hy)
    (hl := hl) (hs := hS)

end BMSZ.Theory.LeviExtension.Effective
