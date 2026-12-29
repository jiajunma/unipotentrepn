import CombUnipotent.Annihilator.FirstDegree
import CombUnipotent.Annihilator.RecoverPowers

/-!
# A criterion for the first degree from regular values of a simple family

The upper condition takes values in an arbitrary subspace V. Later V is
the span of the polynomials of the top orbital components.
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


omit N in
theorem matrix_fixed (z : Coh (P.system c.χ lam)) (δ : B.Weight)
    (hδ : ∀ w : R.weyl, w.val δ = δ) (i : ℕ) (p : B.h → ℂ) :
    Z.matrix P c lam z (p*(⇑δ)^i) = Z.matrix P c lam z p * (⇑δ)^i := by
  have := R.root_geometry.finite
  let : Fintype R.weyl := Fintype.ofFinite _
  rw [← (Z.basis P c lam).b.sum_repr z,map_sum,LinearMap.sum_apply,LinearMap.sum_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,matrix_verma,smul_mul_assoc]
  have hw : R.onCartan w ((⇑δ : B.h → ℂ)^i) = (⇑δ)^i := by rw [R.on_power,hδ]
  exact congrArg (_ • ·) (congrArg (R.onCartan w p * ·) hw)

omit N in
/-- Image in V on all of the homogeneous space of degree m. -/
theorem recover_matrix (u : R.weyl) (m : ℕ) (V : Submodule ℂ (B.h → ℂ))
    (lo : ∀ k < m, ∀ q : Q.Q, R.RegularWeight (lam+q.val) →
      R.DominantWeight (lam+q.val) → Z.numerator P c lam u k (lam+q.val) = 0)
    (hi : ∀ q : Q.Q, R.RegularWeight (lam+q.val) → R.DominantWeight (lam+q.val) →
      Z.numerator P c lam u m (lam+q.val) ∈ V) :
    Powers.space ⊤ m ≤ V.comap (Z.matrix P c lam (Z.irreducible P c lam u)) :=
  Q.recover lam _ R.root_geometry m V (Z.matrix_fixed P c lam _) lo hi

theorem recover_order (u : R.weyl) (m : ℕ)
    (lo : ∀ k < m, ∀ q : Q.Q, R.RegularWeight (lam+q.val) →
      R.DominantWeight (lam+q.val) → Z.numerator P c lam u k (lam+q.val) = 0)
    (ne : ∃ ν, Z.numerator P c lam u m ν ≠ 0) : Z.order P c lam u = m := by
  refine Z.first_unique P c lam ⟨?_,ne⟩
  intro k hk ν
  have h := Z.recover_matrix P c lam u k ⊥
    (fun j hj ↦ lo j (hj.trans hk)) (fun q hr hd ↦ (Submodule.mem_bot (R := ℂ)).mpr (lo k hk q hr hd))
  have e : Z.numerator P c lam u k ν ∈ (⊥ : Submodule ℂ (B.h → ℂ)) :=
    h (Powers.pure Submodule.mem_top k)
  rwa [Submodule.mem_bot] at e

end Standards
end BMSZ.Counting.Continuation.AV
