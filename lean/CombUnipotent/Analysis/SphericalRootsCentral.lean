import CombUnipotent.Analysis.SphericalRootsInvariant

/-! # Centralizing the half-sum follows from orthogonality and positive volumes -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Matrix

variable {R : Signature} {m n z : ℕ} {o : Order R n}
  {H B : Type*} [Group H] [TopologicalSpace H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B}
  {a : Coord R.rank → H} (D : Directions T a)

theorem diagonal_half (X : Full n z) (hx : (principal X).det ≠ 0) {t v : Coord R.rank}
    (h : X * Matrix.diagonal (fun i ↦ exp (ambient o z t i)) =
      Matrix.diagonal (fun i ↦ exp (ambient o z v i)) * X) :
    half R t = half R v := by
  have he : principal X * Matrix.diagonal (fun i ↦ exp (w o t i)) =
      Matrix.diagonal (fun i ↦ exp (w o v i)) * principal X := by
    ext i j
    have hi := congrArg (fun Y : Full n z ↦ Y (.inl i) (.inl j)) h
    simp only [Matrix.mul_diagonal,Matrix.diagonal_mul] at hi ⊢
    exact hi
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,mul_comm _ (principal X).det,det_diagonal,det_diagonal,
    ← exp_sum,← exp_sum,sum o,sum o] at hd
  exact mul_left_cancel₀ two_ne_zero (exp_injective (mul_left_cancel₀ hx hd))

theorem axis_sq (m : ℕ) (v : Coord R.rank) :
    (Polar.Tangent.axis R m v) ⬝ᵥ (Polar.Tangent.axis R m v) = ∑ i, v i * v i := by
  simp [dotProduct,Fintype.sum_sum_type,Polar.Tangent.axis]

theorem axis_unique {v : Coord R.rank} (h : half R (height R) = half R v)
    (h' : (∑ i, height R i * height R i) = ∑ i, v i * v i) : height R = v := by
  have hh : (∑ i, height R i * height R i) = ∑ i, height R i * v i := by
    rw [half_formula,half_formula] at h
    exact h
  have h₀ : (∑ i, (height R i - v i)^2) = 0 := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,
      ← Finset.mul_sum]
    simp only [sq]
    rw [← hh,← h']
    ring
  ext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (height R i - v i))).mp
      h₀ i (Finset.mem_univ _)))

namespace Directions

include D in
theorem central (ho : Orthogonal T) (k : K) (hp : Preserves (D.representation o k))
    (r : ℝ) : (k:H) * a (r • height R) * (k:H)⁻¹ = a (r • height R) := by
  obtain ⟨v,hv⟩ := D.only_axis ho k hp (height R)
  have hs := D.integrate k _ _ hv
  have hi := hs 1
  rw [one_smul,one_smul,mul_inv_eq_iff_eq_mul] at hi
  have h := congrArg (D.representation o) hi
  rw [map_mul,map_mul,D.diagonal,D.diagonal] at h
  have hx : (principal (D.representation o k)).det ≠ 0 := by
    have he := compact_det (D.orthogonal o ho k) hp
    intro hz
    simp [hz] at he
  have hq := D.inner ho k (Polar.Tangent.axis R m (height R)) (Polar.Tangent.axis R m (height R))
  rw [hv,axis_sq,axis_sq] at hq
  have he := axis_unique (diagonal_half _ hx h) hq.symm
  subst v
  exact hs r

end Directions

namespace Adapted

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsTopologicalGroup H] {A : Axis G R} {V : Realization A T}
  {J : Subgroup G} (P : Adapted V J) (U : RootPath V o) (h : Monotone (w o (height R)))

theorem stabilizer (k : J) (hp : Preserves ((P.matrix U h).rep k)) :
    (k:G) ∈ compactPart (U.chart h) J := by
  refine (U.observable.germ.compact_iff h _).mpr ⟨k.property,fun s ↦ ?_⟩
  have hc := P.directions.central P.orthogonal ⟨V.proj k,P.compact k⟩ (o := o) hp
  have hh : (k:G) * A.a (s • height R) * (k:G)⁻¹ = A.a (s • height R) := by
    apply V.lift
    intro r
    rw [smul_smul,map_mul,map_mul,map_inv]
    exact hc (r*s)
  exact (mul_inv_eq_iff_eq_mul.mp hh).symm

end Adapted
end BMSZ.Analysis.Positive.ClassicalRoots
