import CombUnipotent.AC.SquareCorrection
import Mathlib.RingTheory.Smooth.Flat

/-! # A lifting criterion with coordinate derivations -/

noncomputable section

namespace BMSZ.AC.Submersion
open Algebra
open scoped Classical

variable {K R A B ι : Type} [Field K] [CommRing R] [CommRing A] [CommRing B]
  [Fintype ι] [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  (y : ι → R) (D : ι → Derivation K A A)

/-- A right inverse over the ambient ring lifts every square-zero
extension of the coordinate algebra. No bound on the test algebra. -/
theorem formallySmooth_of_dual [FormallySmooth K A]
    (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (hd : ∀ i j, D j (algebraMap R A (y i)) = if i = j then 1 else 0) :
    FormallySmooth R A := by
  refine FormallySmooth.of_comp_surjective fun T _ _ I hI f ↦ ?_
  letI := ((algebraMap R T).comp (algebraMap K R)).toAlgebra
  letI : IsScalarTower K R T := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨v,hv⟩ := FormallySmooth.comp_surjective K A I hI (f.restrictScalars K)
  have eq (a : A) : Ideal.Quotient.mk I (v a) = f a := AlgHom.congr_fun hv a
  let e := fun i ↦ algebraMap R T (y i) - v (algebraMap R A (y i))
  have he (i : ι) : e i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    dsimp only [e]
    rw [map_sub,eq,f.commutes]
    exact sub_self _
  let w := adjust D v e I hI he
  have hw : w.comp (IsScalarTower.toAlgHom K R A) = IsScalarTower.toAlgHom K R T := by
    apply AlgHom.ext_of_adjoin_eq_top hy
    rintro _ ⟨i,rfl⟩
    change adjust D v e I hI he (algebraMap R A (y i)) = algebraMap R T (y i)
    rw [coordinate D v e I hI he _ i (hd i)]
    dsimp only [e]
    ring
  refine ⟨{ w.toRingHom with commutes' := fun r ↦ AlgHom.congr_fun hw r },?_⟩
  exact AlgHom.ext fun a ↦ (reduction D v e I hI he a).trans (eq a)

theorem smooth_of_dual [Smooth K A] [IsNoetherianRing R]
    (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (hd : ∀ i j, D j (algebraMap R A (y i)) = if i = j then 1 else 0) :
    Smooth R A where
  formallySmooth := formallySmooth_of_dual y D hy hd
  finitePresentation := FinitePresentation.of_finiteType.mp
    (FiniteType.of_restrictScalars_finiteType K R A)

end BMSZ.AC.Submersion
