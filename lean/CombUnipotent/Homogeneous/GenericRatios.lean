import CombUnipotent.Homogeneous.RatioTransfer

/-! # The fixed field contains the invariant ratio -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable (π : A →ₐ[K] B) (a : A) (d : B)
  [IsAlgClosed K] [Algebra.FiniteType K B]
variable (p : PrimeSpectrum A) [Algebra A L] [Algebra p.asIdeal.ResidueField L]
  [IsScalarTower A p.asIdeal.ResidueField L] [IsGalois p.asIdeal.ResidueField L]

omit [IsGalois p.asIdeal.ResidueField L] in
theorem ratio_equal (ha : a ∉ p.asIdeal) (hd : GoodDenominator π a d)
    {f : B} (hf : ConstantRatio π a d f)
    (x y : B →ₐ[K] L) (hx : Above π x) (hy : Above π y) :
    x f / x d = y f / y d := by
  have h (z : B →ₐ[K] L) (hz : Above π z) : z (π a) ≠ 0 := by
    rw [hz]
    exact generic_ne p ha
  rw [div_eq_div_iff (denominator_transfer π a d hd x (h x hx))
    (denominator_transfer π a d hd y (h y hy)),mul_comm (y f)]
  exact ratio_transfer π a d hf x y (h x hx) (fun c ↦ (hx c).trans (hy c).symm)

/-- The ratio, computed at any one generic lift, is fixed under the
absolute Galois group and hence comes from the field of the component. -/
theorem generic_ratio (ha : a ∉ p.asIdeal) (hd : GoodDenominator π a d)
    {f : B} (hf : ConstantRatio π a d f) (x : B →ₐ[K] L) (hx : Above π x) :
    ∃ c : p.asIdeal.ResidueField, ∀ y : B →ₐ[K] L, Above π y →
      algebraMap p.asIdeal.ResidueField L c = y f / y d := by
  have h (σ : L ≃ₐ[p.asIdeal.ResidueField] L) : σ (x f / x d) = x f / x d := by
    obtain ⟨y,hy⟩ := closed_lifts π p (L := L) ⟨x,hx⟩ σ
    rw [map_div₀,← hy,← hy]
    exact ratio_equal π a d p ha hd hf _ _ y.property hx
  obtain ⟨c,hc⟩ := fixed_scalar p.asIdeal.ResidueField _ h
  exact ⟨c,fun y hy ↦ hc.trans (ratio_equal π a d p ha hd hf _ _ hx hy)⟩

end BMSZ.Homogeneous
