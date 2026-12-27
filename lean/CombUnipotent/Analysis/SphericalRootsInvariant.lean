import CombUnipotent.Analysis.SphericalRootsUniform

/-! # Preserving the positive frame forces preservation of the radial axes -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Matrix

variable {R : Signature} {m n z : ℕ}

theorem Preserves.inverse {X Y : Full n z} (h : Preserves X) (hy : Y * X = 1) :
    Preserves Y := by
  have hu : Y * frame n z * principal X = frame n z := by
    rw [Matrix.mul_assoc,← h.stable,← Matrix.mul_assoc,hy,Matrix.one_mul]
  have hv : principal X * principal Y = 1 := by
    rw [mul_eq_one_comm,← principal_eq,Matrix.mul_assoc,hu,frame_unit]
  have hw := congrArg (· * principal Y) hu
  rw [Matrix.mul_assoc,hv,Matrix.mul_one] at hw
  intro i j
  rw [← frame_right Y (.inr i) j,hw,frame_left_entry]
where
  frame_left_entry (i : Fin n ⊕ Fin z) (j : Fin n) :
      (frame n z * principal Y) (.inr i) j = 0 := by
    simp only [Matrix.mul_apply,frame,of_apply,Sum.inr_ne_inl,ite_false,zero_mul,Finset.sum_const_zero]

namespace Directions
variable {H B : Type*} [Group H] [TopologicalSpace H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B}
  {a : Coord R.rank → H} (D : Directions T a)
  {o : Order R n}

theorem test_zero (g : H) (hp : Preserves (D.representation o g)) (j : R.Positive)
    (i : Fin R.rank) :
    (D.hom g *ᵥ Pi.single (.inl (.inl (.inr j))) 1) (.inr i) = 0 := by
  obtain ⟨j,rfl⟩ := o.surjective j
  rw [mulVec_single_one]
  have hi := hp (.inr (finSumFinEquiv (.inr i))) j
  change D.hom g (reindex o m (.inr (.inr (finSumFinEquiv (.inr i)))))
    (.inl (.inl (.inr (o j)))) = 0 at hi
  have he : reindex o m (.inr (.inr (finSumFinEquiv (.inr i)))) = .inr i := by
    simp only [reindex,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr,Equiv.symm_apply_apply]
    rfl
  rw [he] at hi
  exact hi

theorem annihilate (ho : Orthogonal T) (k : K) (v : Space R m)
    (hv : ∀ i, (D.hom (k⁻¹ : K) *ᵥ v) (.inr i) = 0) (t : Coord R.rank) :
    (D.hom k *ᵥ Polar.Tangent.axis R m t) ⬝ᵥ v = 0 := by
  have h := D.inner ho k (Polar.Tangent.axis R m t) (D.hom (k⁻¹ : K) *ᵥ v)
  rw [mulVec_mulVec,Subgroup.coe_inv,← map_mul,mul_inv_cancel,map_one,one_mulVec] at h
  rw [h]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases i with i|i
  · change 0 * _ = 0
    rw [zero_mul]
  · exact mul_eq_zero_of_right _ (hv i)

theorem only_axis (ho : Orthogonal T) (k : K) (hp : Preserves (D.representation o k))
    (t : Coord R.rank) :
    ∃ s, D.hom k *ᵥ Polar.Tangent.axis R m t = Polar.Tangent.axis R m s := by
  let v := D.hom k *ᵥ Polar.Tangent.axis R m t
  have hj : Preserves (D.representation o (k⁻¹:K)) :=
    hp.inverse (by rw [Subgroup.coe_inv,← map_mul,inv_mul_cancel,map_one])
  have h₁ (i : R.Positive) : v (.inl (.inl (.inr i))) = 0 := by
    simpa only [v,dotProduct_single,mul_one] using
      D.annihilate ho k _ (D.test_zero _ hj i) t
  have h₂ (i : R.Positive) : v (.inl (.inl (.inl i))) = 0 := by
    let l : Angular R m := Pi.single (.inl (.inr i)) 1
    have he : right R m l =
        Pi.single (.inl (.inl (.inl i))) 1 + Pi.single (.inl (.inl (.inr i))) 1 := by
      ext j
      rcases j with (((j|j)|j)|j) <;> simp [right,l,Pi.single_apply]
    have hh : v ⬝ᵥ right R m l = 0 :=
      D.annihilate ho k _ (D.compact_conj k⁻¹ l).2 t
    rwa [he,dotProduct_add,dotProduct_single,dotProduct_single,h₁,zero_mul,add_zero,mul_one] at hh
  refine ⟨fun i ↦ v (.inr i),?_⟩
  ext i
  rcases i with (((i|i)|i)|i)
  · exact h₂ i
  · exact h₁ i
  · exact D.pure_radial ho k t i
  · rfl

end Directions
end BMSZ.Analysis.Positive.ClassicalRoots
