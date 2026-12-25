import CombUnipotent.Classical.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Prod
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod

/-!
# Coordinate models for BMSZ Lemma 4.1

Real orthogonal and quaternionic symplectic spaces use a minus sign on
both B and L on the negative summand. Split symplectic and quaternionic
orthogonal spaces use the same rotation for L. Dimensions may be zero.
-/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace BMSZ.ClassicalSpace

section SignedSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

omit [Module ℂ V] [Module ℂ W] in
private theorem pair_pos (f : V → ℂ) (g : W → ℂ) (hf : f 0 = 0) (hg : g 0 = 0)
    (pf : ∀ v, v ≠ 0 → 0 < (f v).re) (pg : ∀ w, w ≠ 0 → 0 < (g w).re)
    (x : V × W) (hx : x ≠ 0) : 0 < (f x.1 + g x.2).re := by
  rw [add_re]
  by_cases h₁ : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun h ↦ hx (Prod.ext h₁ h)
    rw [h₁, hf, zero_re, zero_add]
    exact pg _ h₂
  by_cases h₂ : x.2 = 0
  · rw [h₂, hg, zero_re, add_zero]
    exact pf _ h₁
  exact add_pos (pf _ h₁) (pg _ h₂)

private def pairJ (j : V →ₗ⋆[ℂ] V) (k : W →ₗ⋆[ℂ] W) :
    V × W →ₗ⋆[ℂ] V × W where
  toFun x := (j x.1, k x.2)
  map_add' _ _ := Prod.ext (map_add j _ _) (map_add k _ _)
  map_smul' c _ := Prod.ext (map_smulₛₗ j c _) (map_smulₛₗ k c _)

/-- The signed orthogonal sum. The negative summand carries (-B, J, -L),
so the induced positive Hermitian form is the ordinary orthogonal sum. -/
def signedSum (P : ClassicalSpace V) (Q : ClassicalSpace W)
    (hε : Q.ε = P.ε) (hd : Q.d = P.d) : ClassicalSpace (V × W) where
  ε := P.ε
  d := P.d
  ε_sq := P.ε_sq
  d_sq := P.d_sq
  B := P.B.compl₁₂ (LinearMap.fst ℂ V W) (LinearMap.fst ℂ V W) -
    Q.B.compl₁₂ (LinearMap.snd ℂ V W) (LinearMap.snd ℂ V W)
  J := pairJ P.J Q.J
  L := P.L.prodMap (-Q.L)
  B_swap x y := by
    change P.B y.1 x.1 - Q.B y.2 x.2 = P.ε * (P.B x.1 y.1 - Q.B x.2 y.2)
    rw [P.B_swap, Q.B_swap, hε, mul_sub]
  J_sq x := by
    apply Prod.ext
    · exact P.J_sq _
    · change Q.J (Q.J x.2) = (P.ε * P.d) • x.2
      rw [Q.J_sq, hε, hd]
  L_sq x := by
    apply Prod.ext
    · exact P.L_sq _
    · change -Q.L (-Q.L x.2) = P.d • x.2
      rw [map_neg, neg_neg, Q.L_sq, hd]
  B_J x y := by
    change P.B (P.J x.1) (P.J y.1) - Q.B (Q.J x.2) (Q.J y.2) =
      conj (P.B x.1 y.1 - Q.B x.2 y.2)
    rw [P.B_J, Q.B_J, map_sub]
  B_L x y := by
    change P.B (P.L x.1) (P.L y.1) - Q.B (-Q.L x.2) (-Q.L y.2) =
      P.B x.1 y.1 - Q.B x.2 y.2
    rw [P.B_L, LinearMap.BilinForm.neg_left, LinearMap.BilinForm.neg_right, neg_neg, Q.B_L]
  comm x := by
    apply Prod.ext
    · exact P.comm _
    · change Q.J (-Q.L x.2) = -Q.L (Q.J x.2)
      rw [map_neg, Q.comm]
  pos x hx := by
    change 0 < (P.B (P.L x.1) (P.J x.1) - Q.B (-Q.L x.2) (Q.J x.2)).re
    rw [map_neg, LinearMap.neg_apply, sub_neg_eq_add]
    exact pair_pos (fun u ↦ P.B (P.L u) (P.J u)) (fun v ↦ Q.B (Q.L v) (Q.J v))
      (by simp) (by simp) P.pos Q.pos x hx

/-- Negating B and L together preserves h on the second summand. -/
theorem signedSum_h (P : ClassicalSpace V) (Q : ClassicalSpace W)
    (hε : Q.ε = P.ε) (hd : Q.d = P.d) (x y : V × W) :
    (signedSum P Q hε hd).h x y = P.h x.1 y.1 + Q.h x.2 y.2 := by
  change P.B (P.L x.1) (P.J y.1) - Q.B (-Q.L x.2) (Q.J y.2) = _
  rw [map_neg, LinearMap.neg_apply, sub_neg_eq_add]
  rfl

end SignedSum

/-- The coordinate module of complex dimension n. -/
abbrev Coord (n : ℕ) := Fin n → ℂ

private theorem dot_conj {n : ℕ} (x y : Coord n) :
    star x ⬝ᵥ star y = conj (x ⬝ᵥ y) := by
  rw [Matrix.star_dotProduct_star, dotProduct_comm y x]
  rfl

private theorem dot_pos {n : ℕ} (x : Coord n) (hx : x ≠ 0) :
    0 < (x ⬝ᵥ star x).re := by
  change 0 < (∑ i, x i * conj (x i)).re
  rw [Complex.re_sum]
  simp only [Complex.mul_conj, Complex.ofReal_re]
  apply (Finset.sum_pos_iff_of_nonneg fun i _ ↦ normSq_nonneg (x i)).2
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact ⟨i, Finset.mem_univ _, normSq_pos.mpr hi⟩

private theorem two_dot_pos {n : ℕ} (x : Coord n × Coord n) (hx : x ≠ 0) :
    0 < (x.1 ⬝ᵥ star x.1 + x.2 ⬝ᵥ star x.2).re :=
  pair_pos (fun u ↦ u ⬝ᵥ star u) (fun v ↦ v ⬝ᵥ star v)
    (by simp) (by simp) dot_pos dot_pos x hx

/-- The compact real orthogonal block. -/
def compactOrthogonal (n : ℕ) : ClassicalSpace (Coord n) where
  ε := 1
  d := 1
  ε_sq := one_mul _
  d_sq := one_mul _
  B := dotProductBilin ℂ ℂ
  J := (starLinearEquiv ℂ).toLinearMap
  L := LinearMap.id
  B_swap x y := by rw [one_mul]; exact dotProduct_comm y x
  J_sq x := by rw [one_mul, one_smul]; exact star_star x
  L_sq x := (one_smul ℂ x).symm
  B_J x y := dot_conj x y
  B_L _ _ := rfl
  comm _ := rfl
  pos := dot_pos

/-- The B/D model of signature (p,q), distinguished by the parity of p+q. -/
def orthogonal (p q : ℕ) : ClassicalSpace (Coord p × Coord q) :=
  signedSum (compactOrthogonal p) (compactOrthogonal q) rfl rfl

/-- The rotation R(x,y) = (y,-x). -/
def rotation (n : ℕ) : Module.End ℂ (Coord n × Coord n) :=
  (LinearMap.snd ℂ _ _).prod (-(LinearMap.fst ℂ _ _))

/-- The standard complex symplectic form on two coordinate blocks. -/
def alternatingBlock (n : ℕ) : LinearMap.BilinForm ℂ (Coord n × Coord n) :=
  (dotProductBilin ℂ ℂ).compl₁₂ (LinearMap.fst ℂ _ _) (LinearMap.snd ℂ _ _) -
  (dotProductBilin ℂ ℂ).compl₁₂ (LinearMap.snd ℂ _ _) (LinearMap.fst ℂ _ _)

private theorem alternating_swap {n : ℕ} (x y : Coord n × Coord n) :
    alternatingBlock n y x = -1 * alternatingBlock n x y := by
  change y.1 ⬝ᵥ x.2 - y.2 ⬝ᵥ x.1 = -1 * (x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1)
  rw [dotProduct_comm y.1, dotProduct_comm y.2, neg_one_mul, neg_sub]

private theorem rotation_sq {n : ℕ} (x : Coord n × Coord n) :
    rotation n (rotation n x) = (-1 : ℂ) • x := by
  rw [neg_one_smul]
  rfl

/-- The split symplectic model, shared by C and its metaplectic cover. -/
def symplectic (n : ℕ) : ClassicalSpace (Coord n × Coord n) where
  ε := -1
  d := -1
  ε_sq := neg_one_mul _ |>.trans (neg_neg _)
  d_sq := neg_one_mul _ |>.trans (neg_neg _)
  B := alternatingBlock n
  J := (starLinearEquiv ℂ).toLinearMap
  L := rotation n
  B_swap := alternating_swap
  J_sq x := by rw [neg_one_mul, neg_neg, one_smul]; exact star_star x
  L_sq := rotation_sq
  B_J x y := by
    change star x.1 ⬝ᵥ star y.2 - star x.2 ⬝ᵥ star y.1 =
      conj (x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1)
    rw [dot_conj, dot_conj, map_sub]
  B_L x y := by
    change x.2 ⬝ᵥ -y.1 - (-x.1) ⬝ᵥ y.2 = x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1
    rw [dotProduct_neg, neg_dotProduct, neg_sub_neg]
  comm x := Prod.ext rfl (star_neg _)
  pos x hx := by
    change 0 < (x.2 ⬝ᵥ star x.2 - (-x.1) ⬝ᵥ star x.1).re
    rw [neg_dotProduct, sub_neg_eq_add, add_comm]
    exact two_dot_pos x hx

/-- Compact quaternionic symplectic block, with J = -R followed by conjugation. -/
def compactQuaternionic (n : ℕ) : ClassicalSpace (Coord n × Coord n) where
  ε := -1
  d := 1
  ε_sq := neg_one_mul _ |>.trans (neg_neg _)
  d_sq := one_mul _
  B := alternatingBlock n
  J := (-rotation n).comp (starLinearEquiv ℂ).toLinearMap
  L := LinearMap.id
  B_swap := alternating_swap
  J_sq x := by
    change (-star (- -star x.1), - -star (-star x.2)) = ((-1 : ℂ) * 1) • x
    simp only [mul_one, neg_one_smul, star_neg, star_star, neg_neg]
    rfl
  L_sq x := (one_smul ℂ x).symm
  B_J x y := by
    change (-star x.2) ⬝ᵥ (- -star y.1) - (- -star x.1) ⬝ᵥ (-star y.2) =
      conj (x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1)
    rw [neg_neg, neg_neg, neg_dotProduct, dotProduct_neg, neg_sub_neg,
      dot_conj, dot_conj, map_sub]
  B_L _ _ := rfl
  comm _ := rfl
  pos x hx := by
    change 0 < (x.1 ⬝ᵥ (- -star x.1) - x.2 ⬝ᵥ (-star x.2)).re
    rw [neg_neg, dotProduct_neg, sub_neg_eq_add]
    exact two_dot_pos x hx

/-- The C* model for Sp(a,b). The complex signature is (2a,2b). -/
def quaternionicSymplectic (a b : ℕ) :
    ClassicalSpace ((Coord a × Coord a) × (Coord b × Coord b)) :=
  signedSum (compactQuaternionic a) (compactQuaternionic b) rfl rfl

/-- The D* model for O*(2n). Both J and L use R, and J also conjugates. -/
def quaternionicOrthogonal (n : ℕ) : ClassicalSpace (Coord n × Coord n) where
  ε := 1
  d := -1
  ε_sq := one_mul _
  d_sq := neg_one_mul _ |>.trans (neg_neg _)
  B := (dotProductBilin ℂ ℂ).compl₁₂ (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _) +
    (dotProductBilin ℂ ℂ).compl₁₂ (LinearMap.snd ℂ _ _) (LinearMap.snd ℂ _ _)
  J := (rotation n).comp (starLinearEquiv ℂ).toLinearMap
  L := rotation n
  B_swap x y := by
    change y.1 ⬝ᵥ x.1 + y.2 ⬝ᵥ x.2 = 1 * (x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2)
    rw [dotProduct_comm y.1, dotProduct_comm y.2, one_mul]
  J_sq x := by
    change (star (-star x.1), -star (star x.2)) = ((1 : ℂ) * -1) • x
    simp only [one_mul, neg_one_smul, star_neg, star_star]
    rfl
  L_sq := rotation_sq
  B_J x y := by
    change star x.2 ⬝ᵥ star y.2 + (-star x.1) ⬝ᵥ (-star y.1) =
      conj (x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2)
    rw [neg_dotProduct, dotProduct_neg, neg_neg, dot_conj, dot_conj, map_add, add_comm]
  B_L x y := by
    change x.2 ⬝ᵥ y.2 + (-x.1) ⬝ᵥ (-y.1) = x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2
    rw [neg_dotProduct, dotProduct_neg, neg_neg, add_comm]
  comm x := Prod.ext (star_neg _) rfl
  pos x hx := by
    change 0 < (x.2 ⬝ᵥ star x.2 + (-x.1) ⬝ᵥ (-star x.1)).re
    rw [neg_dotProduct, dotProduct_neg, neg_neg, add_comm]
    exact two_dot_pos x hx

section Signature

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The BMSZ signature. For d = -1 the +1 eigenspace of S is the +i eigenspace of L. -/
def gradingSignature (C : ClassicalSpace V) : ℕ × ℕ :=
  (Module.finrank ℂ (Module.End.eigenspace C.S 1),
   Module.finrank ℂ (Module.End.eigenspace C.S (-1)))

private lemma eq_zero_of_neg_fixed {x : V} (h : -x = x) : x = 0 := by
  have h₂ : (2 : ℂ) • x = 0 := by
    rw [two_smul]
    exact neg_eq_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

private theorem diagonal_signature (C : ClassicalSpace (V × W))
    (hd : C.d = 1) (hL : ∀ x, C.L x = (x.1, -x.2)) :
    C.gradingSignature = (Module.finrank ℂ V, Module.finrank ℂ W) := by
  have hs (x : V × W) : C.S x = (x.1, -x.2) := by
    rw [S, LinearMap.smul_apply, hd, phase, if_pos rfl, inv_one, one_smul, hL]
  have hp : Module.End.eigenspace C.S 1 = LinearMap.range (LinearMap.inl ℂ V W) := by
    rw [LinearMap.range_inl]
    apply Submodule.ext
    intro x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, LinearMap.snd_apply, one_smul, hs]
    refine ⟨fun h ↦ eq_zero_of_neg_fixed (congrArg Prod.snd h), fun h ↦ ?_⟩
    refine Prod.ext rfl ?_
    change -x.2 = x.2
    rw [h, neg_zero]
  have hm : Module.End.eigenspace C.S (-1) = LinearMap.range (LinearMap.inr ℂ V W) := by
    rw [LinearMap.range_inr]
    apply Submodule.ext
    intro x
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, LinearMap.fst_apply, neg_one_smul, hs]
    refine ⟨fun h ↦ eq_zero_of_neg_fixed (congrArg Prod.fst h.symm), fun h ↦ ?_⟩
    refine Prod.ext ?_ rfl
    change x.1 = -x.1
    rw [h, neg_zero]
  rw [gradingSignature, hp, hm]
  exact Prod.ext (LinearMap.finrank_range_of_inj LinearMap.inl_injective)
    (LinearMap.finrank_range_of_inj LinearMap.inr_injective)

/-- Every orthogonal signature occurs, including the definite and zero cases. -/
theorem orthogonal_signature (p q : ℕ) :
    (orthogonal p q).gradingSignature = (p, q) := by
  rw [diagonal_signature (orthogonal p q) rfl (fun _ ↦ rfl)]
  simp only [Coord, Module.finrank_pi, Fintype.card_fin]

/-- The C* model realizes every pair of even complex dimensions. -/
theorem quaternionicSymplectic_signature (a b : ℕ) :
    (quaternionicSymplectic a b).gradingSignature = (2 * a, 2 * b) := by
  rw [diagonal_signature (quaternionicSymplectic a b) rfl (fun _ ↦ rfl)]
  simp only [Coord, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, two_mul]

/-- The eigenspace for the rotation with eigenvalue z is the graph of multiplication by z. -/
theorem rotation_eigenspace (n : ℕ) (z : ℂ) (hz : z * z = -1) :
    Module.End.eigenspace (rotation n) z =
    LinearMap.range ((LinearMap.id : Module.End ℂ (Coord n)).prod (z • LinearMap.id)) := by
  apply Submodule.ext
  intro x
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    exact ⟨x.1, Prod.ext rfl (congrArg Prod.fst h.symm)⟩
  · rintro ⟨v, rfl⟩
    refine Prod.ext rfl ?_
    change -v = z • z • v
    rw [smul_smul, hz, neg_one_smul]

private theorem rotation_finrank {n : ℕ} (C : ClassicalSpace (Coord n × Coord n))
    (hd : C.d = -1) (hL : C.L = rotation n) (a : ℂ) (ha : a * a = 1) :
    Module.finrank ℂ (Module.End.eigenspace C.S a) = n := by
  have hz : (I * a) * (I * a) = -1 := by
    rw [mul_mul_mul_comm, I_mul_I, ha, mul_one]
  have h : Module.End.eigenspace C.S a = Module.End.eigenspace (rotation n) (I * a) := by
    apply Submodule.ext
    intro x
    have hn : (-1 : ℂ) ≠ 1 := by
      intro he
      exact one_ne_zero (eq_zero_of_neg_fixed he)
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, S,
      LinearMap.smul_apply, hd, phase, if_neg hn, hL, inv_smul_eq_iff₀ I_ne_zero, smul_smul]
  have hinj : Function.Injective ((LinearMap.id : Module.End ℂ (Coord n)).prod
      ((I * a) • LinearMap.id)) := fun _ _ he ↦ congrArg Prod.fst he
  rw [h, rotation_eigenspace n _ hz, LinearMap.finrank_range_of_inj hinj]
  exact (Module.finrank_pi ℂ).trans (Fintype.card_fin n)

/-- The split symplectic space of real dimension 2n has signature (n,n). -/
theorem symplectic_signature (n : ℕ) :
    (symplectic n).gradingSignature = (n, n) :=
  Prod.ext (rotation_finrank (symplectic n) rfl rfl 1 (one_mul _))
    (rotation_finrank (symplectic n) rfl rfl (-1) ((neg_one_mul _).trans (neg_neg _)))

/-- The quaternionic orthogonal model has balanced signature. -/
theorem quaternionicOrthogonal_signature (n : ℕ) :
    (quaternionicOrthogonal n).gradingSignature = (n, n) :=
  Prod.ext (rotation_finrank (quaternionicOrthogonal n) rfl rfl 1 (one_mul _))
    (rotation_finrank (quaternionicOrthogonal n) rfl rfl (-1) ((neg_one_mul _).trans (neg_neg _)))

variable (C : ClassicalSpace V)

/-- The two graded pieces split the ambient space, even when L has eigenvalues ±i. -/
theorem grading_isCompl :
    IsCompl (Module.End.eigenspace C.S 1) (Module.End.eigenspace C.S (-1)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hy
    rw [Module.End.mem_eigenspace_iff, one_smul] at hx
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hy
    exact eq_zero_of_neg_fixed (hy.symm.trans hx)
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro x
    refine ⟨(2 : ℂ)⁻¹ • (x + C.S x), (2 : ℂ)⁻¹ • (x - C.S x), ?_, ?_, ?_⟩
    · apply (Module.End.eigenspace C.S 1).smul_mem
      rw [Module.End.mem_eigenspace_iff, map_add, C.S_sq, one_smul, add_comm]
    · apply (Module.End.eigenspace C.S (-1)).smul_mem
      rw [Module.End.mem_eigenspace_iff, map_sub, C.S_sq, neg_one_smul, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

/-- The complex dimension is the sum of the signature entries. -/
theorem gradingSignature_sum [FiniteDimensional ℂ V] :
    C.gradingSignature.1 + C.gradingSignature.2 = Module.finrank ℂ V :=
  Submodule.finrank_add_eq_of_isCompl C.grading_isCompl

/-- On the positive piece the signature form agrees with the positive Hermitian form. -/
theorem H_of_mem_positive {x : V} (hx : x ∈ Module.End.eigenspace C.S 1) (y : V) :
    C.H x y = C.h x y := by
  rw [Module.End.mem_eigenspace_iff, one_smul] at hx
  simpa only [hx] using C.H_S x y

/-- On the negative piece the signature form is the opposite of the positive Hermitian form. -/
theorem H_of_mem_negative {x : V} (hx : x ∈ Module.End.eigenspace C.S (-1)) (y : V) :
    C.H x y = -C.h x y := by
  rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hx
  rw [← C.H_S, hx, H, H, LinearMap.BilinForm.neg_left, mul_neg, neg_neg]

/-- Distinct graded pieces are orthogonal for the signature form. -/
theorem H_orthogonal {x y : V} (hx : x ∈ Module.End.eigenspace C.S 1)
    (hy : y ∈ Module.End.eigenspace C.S (-1)) : C.H x y = 0 := by
  apply eq_zero_of_neg_fixed
  calc
    -C.H x y = -C.h x y := by rw [C.H_of_mem_positive hx]
    _ = C.H x y := by
      rw [← C.h_conj, ← C.H_conj y x, C.H_of_mem_negative hy, map_neg]

/-- A positive subspace for H has dimension at most the positive signature entry. -/
theorem finrank_le_positive [FiniteDimensional ℂ V] (U : Submodule ℂ V)
    (hU : ∀ x ∈ U, x ≠ 0 → 0 < (C.H x x).re) : Module.finrank ℂ U ≤ C.gradingSignature.1 := by
  have h : Disjoint U (Module.End.eigenspace C.S (-1)) := by
    rw [Submodule.disjoint_def]
    intro x hx hy
    by_contra hn
    have hp := hU x hx hn
    rw [C.H_of_mem_negative hy, neg_re] at hp
    exact (neg_neg_of_pos (C.h_pos hn)).not_ge hp.le
  apply Nat.le_of_add_le_add_right (b := C.gradingSignature.2)
  rw [C.gradingSignature_sum]
  exact Submodule.finrank_add_finrank_le_of_disjoint h

private theorem positive_le_of_isometry [FiniteDimensional ℂ W] (D : ClassicalSpace W)
    (e : V ≃ₗ[ℂ] W) (he : ∀ x, D.H (e x) (e x) = C.H x x) :
    C.gradingSignature.1 ≤ D.gradingSignature.1 := by
  change Module.finrank ℂ (Module.End.eigenspace C.S 1) ≤ _
  rw [← e.finrank_map_eq]
  apply D.finrank_le_positive
  rintro _ ⟨x, hx, rfl⟩ hn
  change 0 < (D.H (e x) (e x)).re
  rw [he, C.H_of_mem_positive hx]
  exact C.h_pos (fun h ↦ hn (by rw [h, map_zero]))

/-- The grading signature is intrinsic to H, independent of the choice of compatible L. -/
theorem gradingSignature_eq_of_isometry [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (D : ClassicalSpace W) (e : V ≃ₗ[ℂ] W) (he : ∀ x, D.H (e x) (e x) = C.H x x) :
    C.gradingSignature = D.gradingSignature := by
  have hp := le_antisymm (C.positive_le_of_isometry D e he)
    (D.positive_le_of_isometry C e.symm fun y ↦ by rw [← he, e.apply_symm_apply])
  have ht := C.gradingSignature_sum.trans (e.finrank_eq.trans D.gradingSignature_sum.symm)
  rw [hp] at ht
  exact Prod.ext hp (Nat.add_left_cancel ht)

/-- For fixed d, B and J, varying the compatible L preserves the signature. -/
theorem gradingSignature_eq_of_B_J [FiniteDimensional ℂ V] (D : ClassicalSpace V)
    (hd : D.d = C.d) (hB : D.B = C.B) (hJ : D.J = C.J) :
    C.gradingSignature = D.gradingSignature := by
  apply C.gradingSignature_eq_of_isometry D (LinearEquiv.refl ℂ V)
  intro x
  simp only [H, hd, hB, hJ, LinearEquiv.refl_apply]

/-- Negating the normalized grading exchanges the two signature entries, as in (6.1). -/
theorem gradingSignature_swap (D : ClassicalSpace V) (hs : ∀ x, D.S x = -C.S x) :
    D.gradingSignature = C.gradingSignature.swap := by
  have h (a : ℂ) : Module.End.eigenspace D.S a = Module.End.eigenspace C.S (-a) := by
    apply Submodule.ext
    intro x
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, hs, neg_smul,
      neg_eq_iff_eq_neg]
  rw [gradingSignature, gradingSignature, h, h (-1), neg_neg]
  rfl

/-- B pairs grades whose product is d. For d = -1 each graded piece is totally isotropic. -/
theorem B_zero_of_grades {x y : V} {a b : ℂ}
    (hx : x ∈ Module.End.eigenspace C.S a) (hy : y ∈ Module.End.eigenspace C.S b)
    (hne : a * b ≠ C.d) : C.B x y = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hx hy
  have he := C.B_S x y
  rw [hx, hy, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, ← mul_assoc] at he
  exact (mul_eq_zero.mp (show (a * b - C.d) * C.B x y = 0 by
    rw [sub_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- For d = -1, conjugation by J identifies the two graded spaces anti-linearly. -/
def gradingExchange (hd : C.d = -1) :
    Module.End.eigenspace C.S 1 ≃ₗ⋆[ℂ] Module.End.eigenspace C.S (-1) := by
  let U := Module.End.eigenspace C.S 1
  let W' := Module.End.eigenspace C.S (-1)
  have hm (x : V) : C.J x ∈ W' ↔ x ∈ U := by
    change C.J x ∈ Module.End.eigenspace C.S (-1) ↔ x ∈ Module.End.eigenspace C.S 1
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, neg_one_smul, one_smul]
    have he : C.S x = x ↔ C.J (C.S x) = C.J x := C.J_injective.eq_iff.symm
    rw [he, C.J_S, hd, neg_one_smul, neg_eq_iff_eq_neg]
  let f : U →ₗ⋆[ℂ] W' := (C.J.comp U.subtype).codRestrict W' (fun x ↦ (hm x).2 x.property)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (C.J_injective (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx⟩ := C.J_surjective y
    refine ⟨⟨x, (hm x).1 ?_⟩, Subtype.ext hx⟩
    rw [hx]
    exact y.property

/-- The equality of the two signature entries follows from J, independently of the model. -/
theorem gradingSignature_eq_of_d_neg [FiniteDimensional ℂ V] (hd : C.d = -1) :
    C.gradingSignature.1 = C.gradingSignature.2 := by
  let U := Module.End.eigenspace C.S 1
  let b := (Module.finBasis ℂ U).equivFun
  let j : U ≃ₗ⋆[ℂ] U := (b.trans (starLinearEquiv ℂ)).trans b.symm
  let e : U ≃ₗ[ℂ] Module.End.eigenspace C.S (-1) := j.trans (C.gradingExchange hd)
  exact e.finrank_eq

/-- For d = 1, both eigenspaces of S are nondegenerate for the bilinear form. -/
theorem grading_nondegenerate [FiniteDimensional ℂ V] (hd : C.d = 1)
    (a : ℂ) (ha : a = 1 ∨ a = -1) :
    (C.B.restrict (Module.End.eigenspace C.S a)).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  have hs : C.S = C.L := by rw [S, hd, phase, if_pos rfl, inv_one, one_smul]
  have hL : C.L x = a • (x : V) := by
    rw [← hs]
    exact Module.End.mem_eigenspace_iff.mp x.property
  have hJ : C.J x ∈ Module.End.eigenspace C.S a := by
    rw [Module.End.mem_eigenspace_iff, LinearMap.congr_fun hs (C.J x), ← C.comm, hL, map_smulₛₗ]
    rcases ha with rfl | rfl <;> simp
  have hz : C.B x (C.J x) = 0 := hx ⟨C.J x, hJ⟩
  apply Subtype.ext
  change (x : V) = 0
  by_contra h
  have hpos := C.pos x h
  rw [hL, LinearMap.BilinForm.smul_left, hz, mul_zero, zero_re] at hpos
  exact lt_irrefl _ hpos

/-- A nonsingular skew matrix cannot have odd order over ℂ. -/
private theorem even_of_alternating [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V)
    (hn : B.Nondegenerate) (hs : ∀ x y, B y x = -B x y) : Even (Module.finrank ℂ V) := by
  let b := Module.finBasis ℂ V
  let A := LinearMap.BilinForm.toMatrix b B
  have hdet : A.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have ht : A.transpose = -A := by
    apply Matrix.ext
    intro i j
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply]
    exact hs (b i) (b j)
  by_contra h
  have heq := Matrix.det_transpose A
  rw [ht, Matrix.det_neg, Fintype.card_fin, (Nat.not_even_iff_odd.mp h).neg_one_pow,
    neg_one_mul] at heq
  exact hdet (eq_zero_of_neg_fixed heq)

/-- The C* condition forces even complex dimensions on both eigenspaces. -/
theorem gradingSignature_even [FiniteDimensional ℂ V] (hε : C.ε = -1) (hd : C.d = 1) :
    Even C.gradingSignature.1 ∧ Even C.gradingSignature.2 := by
  have h (a : ℂ) (ha : a = 1 ∨ a = -1) : Even (Module.finrank ℂ (Module.End.eigenspace C.S a)) := by
    refine even_of_alternating _ (C.grading_nondegenerate hd a ha) ?_
    intro x y
    change C.B (y : V) x = -C.B (x : V) y
    rw [C.B_swap, hε, neg_one_mul]
  exact ⟨h 1 (.inl rfl), h (-1) (.inr rfl)⟩

end Signature

end BMSZ.ClassicalSpace
