import CombUnipotent.AC.JacobianLift

/-! # Flat principal opens from a right inverse at a point -/

noncomputable section

namespace BMSZ.AC.Submersion
open Algebra
open scoped Classical

variable {K R A B ι : Type} [Field K] [CommRing R] [CommRing A] [CommRing B]
  [Fintype ι] [Algebra K R] [Algebra K A] [Algebra R A] [IsScalarTower K R A]
  (y : ι → R) (D : ι → Derivation K A A)

variable [Smooth K A] [IsNoetherianRing R]

theorem smooth_away (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (B : Type) [CommRing B] [Algebra K B] [Algebra R B] [Algebra A B]
    [IsScalarTower K R B] [IsScalarTower R A B] [IsScalarTower K A B]
    [IsLocalization.Away (jacobian y D).det B] :
    Smooth R B := by
  letI : FormallyEtale A B := FormallyEtale.of_isLocalization
    (Rₘ := B) (Submonoid.powers (jacobian y D).det)
  letI : Smooth A B := Smooth.of_isLocalization_Away (jacobian y D).det
  letI : Smooth K B := Smooth.comp K A B
  apply smooth_of_unit y (fun i ↦ push B (D i)) hy
  rw [← determinant_image]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem flat_away (hy : Algebra.adjoin K (Set.range y) = ⊤) :
    Module.Flat R (Localization.Away (jacobian y D).det) := by
  letI := smooth_away y D hy (Localization.Away (jacobian y D).det)
  infer_instance

omit [Smooth K A] [IsNoetherianRing R] in
theorem det_at_point (a : A →ₐ[K] K)
    (ha : ∀ i j, a (D j (algebraMap R A (y i))) = if i = j then 1 else 0) :
    a (jacobian y D).det = 1 := by
  have eq : a.toRingHom.mapMatrix (jacobian y D) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact ha i j
  change a.toRingHom (jacobian y D).det = _
  rw [RingHom.map_det,eq,Matrix.det_one]

/-- A principal neighbourhood normalized to take value one at the test
point. The determinant of the empty matrix is also one. -/
theorem neighbourhood (hy : Algebra.adjoin K (Set.range y) = ⊤)
    (a : A →ₐ[K] K)
    (ha : ∀ i j, a (D j (algebraMap R A (y i))) = if i = j then 1 else 0) :
    ∃ g : A, a g = 1 ∧ Module.Flat R (Localization.Away g) :=
  ⟨_,det_at_point y D a ha,flat_away y D hy⟩

end BMSZ.AC.Submersion
