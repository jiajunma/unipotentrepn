import CombUnipotent.AC.GraphHomotopy
import CombUnipotent.AC.GraphFlat
import CombUnipotent.AC.GraphTensor

/-! # The first graph homology on a principal open -/

noncomputable section

namespace BMSZ.AC.Graph
open MvPolynomial TensorProduct
open scoped TensorProduct Classical

variable (k ι : Type) [Field k]
variable (A M : Type) [CommRing A] [Algebra k A] [Algebra (MvPolynomial ι k) A]
  [IsScalarTower k (MvPolynomial ι k) A]
  [AddCommGroup M] [Module k M] [Module (MvPolynomial ι k) M] [IsScalarTower k (MvPolynomial ι k) M]

section Change

variable (B : Type) [CommRing B] [Algebra A B] [Algebra k B] [Algebra (MvPolynomial ι k) B]
  [IsScalarTower k A B] [IsScalarTower (MvPolynomial ι k) A B]
  [IsScalarTower k (MvPolynomial ι k) B]

local notation "e" => AlgebraTensorModule.cancelBaseChange k A B B M

theorem base_step (i : ι) (b : B) (u : A ⊗[k] M) :
    step k ι B M i (e (b ⊗ₜ[A] u)) = e (b ⊗ₜ[A] step k ι A M i u) := by
  induction u using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add,tmul_add,ha,hb]
  | tmul a m =>
    simp only [AlgebraTensorModule.cancelBaseChange_tmul,step_tmul,
      tmul_sub,map_sub,smul_assoc]

/-- Changing the two graph arrows agrees with tensoring both maps. -/
theorem base_exact_iff :
    Function.Exact (second (step k ι B M)) (first (step k ι B M)) ↔
      Function.Exact ((second (step k ι A M)).lTensor B)
        ((first (step k ι A M)).lTensor B) :=
  Function.Exact.iff_of_ladder_linearEquiv
    (second_transport _ _ e (base_step k ι A M B))
    (first_transport _ _ e (base_step k ι A M B))

end Change

local notation "D" => step k ι A M
variable [IsAlgClosed k] [Algebra.FiniteType k A] {q : A}

/-- The class of each first cycle vanishes after multiplication by a
power of the specified polynomial. The exponent can depend on the cycle. -/
theorem first_torsion (H : Along k (MvPolynomial ι k) M q) (z : ι →₀ A ⊗[k] M)
    (hz : first D z = 0) : ∃ n : ℕ, q ^ n • z ∈ LinearMap.range (second D) := by
  let π := (LinearMap.range (second D)).mkQ
  have loc (g : A) (hg : Module.Flat (MvPolynomial ι k) (Localization.Away g)) :
      (1 : Localization.Away g) ⊗ₜ[A] π z = 0 := by
    let B := Localization.Away g
    have he := (base_exact_iff k ι A M B).mp (flat_exact k ι B M)
    obtain ⟨w,hw⟩ := (he (1 ⊗ₜ[A] z)).mp (by rw [LinearMap.lTensor_tmul,hz,tmul_zero])
    rw [← LinearMap.lTensor_tmul,← hw]
    exact (Module.Flat.lTensor_exact B (LinearMap.exact_map_mkQ_range (second D)) _).mpr ⟨w,rfl⟩
  obtain ⟨n,hn⟩ := Along.torsion k (MvPolynomial ι k) M H (π z)
    (fun p hp ↦ first_ann k ι A M p hp z hz) loc
  rw [← map_smul] at hn
  exact ⟨n,(Submodule.Quotient.mk_eq_zero _).mp hn⟩

/-- The actual graph complex of the localized algebra is exact in
degree one under the support-restricted flatness condition. -/
theorem first_away (H : Along k (MvPolynomial ι k) M q) :
    Function.Exact (second (step k ι (Localization.Away q) M))
      (first (step k ι (Localization.Away q) M)) :=
  (base_exact_iff k ι A M (Localization.Away q)).mpr
    (away_exact q _ _ (step_complex k ι A M) (first_torsion k ι A M H))

end BMSZ.AC.Graph
