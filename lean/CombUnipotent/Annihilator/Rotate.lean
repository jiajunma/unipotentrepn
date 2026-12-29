import CombUnipotent.Annihilator.Detection

/-!
# Returning a matrix coefficient to the integral isotypic space

By Lemma 3.5 a row indexed by v has support in the right coset vH.
Left multiplication by the inverse of v therefore produces a linear
combination of elements of H. This also evaluates every invariant pairing.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]

open Flag.Roots

/-- The matrix of a simple family translated back along its row index. -/
def rotate (v : R.weyl) (p : B.h → ℂ) : B.h → ℂ :=
  R.onCartan v⁻¹ (Z.matrix P c lam (Z.irreducible P c lam v) p)

theorem rotate_sum [Fintype R.weyl] (v : R.weyl) (p : B.h → ℂ) :
    Z.rotate P c lam v p =
      ∑ w, (Z.jantzen P c lam v w : ℂ) • R.onCartan (v⁻¹*w) p := by
  rw [rotate,Z.expansion P c lam,map_sum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,map_smul,Z.matrix_verma,map_mul,mul_apply_eq_comp]

theorem rotate_mem (v : R.weyl) {S : Submodule ℂ (B.h → ℂ)}
    (h : Preserves (integralPolys R lam) S) (p : B.h → ℂ) (hp : p ∈ S) :
    Z.rotate P c lam v p ∈ S := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  rw [Z.rotate_sum]
  apply Submodule.sum_mem
  intro w _
  by_cases he : v⁻¹*w ∈ R.integralGroup lam
  · exact S.smul_mem _ (h ⟨_,he⟩ p hp)
  rw [Z.lemma_3_5 P c lam v w he,Int.cast_zero,zero_smul]
  exact S.zero_mem

omit N in
theorem pair_verma
    (f : (rightAction P c lam).IntertwiningMap (integralPolys R lam).dual)
    (v w : R.weyl) (h : v⁻¹*w ∈ R.integralGroup lam) (p : B.h → ℂ) :
    f ((Z.basis P c lam).b w) p =
      f ((Z.basis P c lam).b v) (R.onCartan (v⁻¹*w) p) := by
  let g : R.integralGroup lam := ⟨_,h⟩
  have he : rightAction P c lam g⁻¹ ((Z.basis P c lam).b v) = (Z.basis P c lam).b w := by
    have e : rightAction P c lam g⁻¹ ((Z.basis P c lam).b v) =
        (Z.basis P c lam).b (v * (g⁻¹).val⁻¹) :=
      (Z.basis P c lam).right (P.invariant c lam A.centre.2 T.invariantCharacters)
        (Q.integralIn lam g⁻¹) v
    rw [e,Subgroup.coe_inv,inv_inv,show v * g.val = w from mul_inv_cancel_left v w]
  have e := Detects.invariant f g⁻¹ ((Z.basis P c lam).b v) p
  rw [he,inv_inv] at e
  exact e

theorem pair_simple
    (f : (rightAction P c lam).IntertwiningMap (integralPolys R lam).dual)
    (v : R.weyl) (p : B.h → ℂ) :
    f (Z.irreducible P c lam v) p =
      f ((Z.basis P c lam).b v) (Z.rotate P c lam v p) := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  rw [Z.rotate_sum,Z.expansion P c lam,map_sum,LinearMap.sum_apply,map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul,map_smul,LinearMap.smul_apply]
  by_cases he : v⁻¹*w ∈ R.integralGroup lam
  · rw [Z.pair_verma P c lam f v w he]
  rw [Z.lemma_3_5 P c lam v w he,Int.cast_zero,zero_smul,zero_smul]

end Standards
end BMSZ.Counting.Continuation.AV
