import CombUnipotent.Homogeneous.FrameOpen

/-! # Polynomial sections on every closed fibre, independent on one open set -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {A B K L : Type*} [CommRing A] [CommRing B] [Field K] [Field L]
variable {C R : Type*} [CommRing C] [CommRing R] [Algebra K A] [Algebra K B]
  [Algebra K C] [Algebra K R] [Algebra K L]
variable (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
  [Algebra A L] [Algebra p.asIdeal.ResidueField L] [IsScalarTower A p.asIdeal.ResidueField L]
  [IsScalarTower K A L] [IsAlgClosed L] [Algebra.FiniteType K B] (π : A →ₐ[K] B)
variable {ι : Type*} [Fintype ι] (T : Matrix ι ι (B ⊗[K] B)) (U : Matrix ι ι B)
variable [DecidableEq ι] [IsGalois p.asIdeal.ResidueField L] [IsAlgClosed K]

include hp L in
omit [IsGalois p.asIdeal.ResidueField L] in
/-- The chosen principal open meets the actual image, even if that
image is a proper subset of its affine closure. -/
theorem point_on_image (hi : Function.Injective π) {a : A} (ha : a ∉ p.asIdeal) :
    ∃ u : B →ₐ[K] K, u (π a) ≠ 0 := by
  obtain ⟨x,hx⟩ := generic_point (L := L) p hp π
    (fun _ h ↦ (hi (h.trans (map_zero π).symm)).symm ▸ p.asIdeal.zero_mem)
  obtain ⟨u,hu,_⟩ := specialize x (a := π a) (by rw [hx]; exact generic_ne p ha)
  exact ⟨u,hu⟩

omit [Algebra.FiniteType K B] [IsAlgClosed K] [DecidableEq ι] in
/-- Scale by a function on the base to extend the frame identity,
allowing zero columns off its domain of invertibility. -/
theorem extend_frame (a : A)
    (he : ∀ u v : B →ₐ[K] K, u (π a) ≠ 0 → (∀ c, u (π c) = v (π c)) →
      evaluated T u v * U.map v = U.map u) (u v : B →ₐ[K] K)
    (huv : ∀ c, u (π c) = v (π c)) :
    evaluated T u v * (π a • U).map v = (π a • U).map u := by
  rw [Matrix.map_smul' v _ _ (map_mul v),Matrix.map_smul' u _ _ (map_mul u),
    ← huv,Matrix.mul_smul]
  by_cases h : u (π a) = 0
  · rw [h,zero_smul,zero_smul]
  rw [he u v h huv]

include hp L in
/-- A simultaneous frame with entries in B over one principal open of
the base. Its compatibility is global. -/
theorem uniform_frame (hi : Function.Injective π) (ht : PointCocycle π T K) :
    ∃ a ∉ p.asIdeal, ∃ M : Matrix ι ι B,
      (∀ x y : B →ₐ[K] K, (∀ c, x (π c) = y (π c)) →
        evaluated T x y * M.map y = M.map x) ∧
      (∀ x : B →ₐ[K] K, x (π a) ≠ 0 → x M.det ≠ 0) ∧
      ∃ x : B →ₐ[K] K, x (π a) ≠ 0 := by
  obtain ⟨M,he,hd⟩ := lift_frame (L := L) π p hp hi _
    (fibre_cocycle π T ht) (separated T _)
  obtain ⟨a,ha,he'⟩ := spread_frame (L := L) p hp π T M
    (fun x y hx hy ↦ he ⟨x,hx⟩ ⟨y,hy⟩)
  obtain ⟨b,hb,hb'⟩ := spread_ne (L := L) p hp π (t := M.det)
    (fun x hx ↦ by rw [AlgHom.map_det]; exact hd ⟨x,hx⟩)
  have hn := p.isPrime.mul_notMem ha hb
  refine ⟨a * b,hn,π a • M,extend_frame π T M a he',?_,
    point_on_image (L := L) p hp π hi hn⟩
  intro x hx
  rw [map_mul,map_mul,mul_ne_zero_iff] at hx
  rw [Matrix.det_smul,map_mul,map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx.1) (hb' x hx.2)

end BMSZ.Homogeneous
