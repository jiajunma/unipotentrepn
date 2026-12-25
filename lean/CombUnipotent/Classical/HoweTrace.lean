import CombUnipotent.Classical.Howe
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Data.Complex.BigOperators

/-!
# The corrected symplectic form on Hom

Transport the positive form of Lemma 4.1 to an inner product for the duration
of a trace calculation. The corrected symplectic pairing gives a sum of
positive Hermitian squares, with no positivity hypothesis on the Howe space.
-/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace BMSZ.ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (C : ClassicalSpace V) (D : ClassicalSpace W)

/-- Complex conjugation on the Howe space. It acts by J' φ J⁻¹. -/
def homJ : (V →ₗ[ℂ] W) →ₗ⋆[ℂ] (V →ₗ[ℂ] W) where
  toFun f := (C.ε * C.d) • (D.J.comp (f.comp C.J))
  map_add' f g := by ext x; simp [smul_add]
  map_smul' a f := by ext x; simp [smul_comm (C.ε * C.d)]

theorem homJ_apply (f : V →ₗ[ℂ] W) (x : V) : C.homJ D f x = (C.ε * C.d) • D.J (f (C.J x)) :=
  rfl

theorem homJ_apply_J (f : V →ₗ[ℂ] W) (x : V) : C.homJ D f (C.J x) = D.J (f x) := by
  have hreal : conj (C.ε * C.d) = C.ε * C.d := by
    rcases C.ε_cases with a | a <;> rcases C.d_cases with b | b <;> simp [a, b]
  rw [homJ_apply, C.J_sq, map_smul, map_smulₛₗ]
  change (C.ε * C.d) • (conj (C.ε * C.d) • D.J (f x)) = _
  rw [hreal, smul_smul, mul_mul_mul_comm, C.ε_sq, C.d_sq, one_mul, one_smul]

theorem homJ_sq (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    C.homJ D (C.homJ D f) = f := by
  ext x
  obtain ⟨u, rfl⟩ := C.J_surjective x
  obtain ⟨v, rfl⟩ := C.J_surjective u
  rw [homJ_apply_J, homJ_apply_J, D.J_sq, C.J_sq, map_smul, hd.ε_eq, hd.d_eq, neg_mul_neg]

theorem homJ_homL (f : V →ₗ[ℂ] W) :
    C.homJ D (C.homL D f) = C.homL D (C.homJ D f) := by
  ext x
  rw [homJ_apply, homL_apply, homL_apply, homJ_apply, D.comm, C.comm, map_smul]

/-- The real structure exchanges the two eigenspaces of L on Hom. -/
theorem homJ_mem_creation (f : V →ₗ[ℂ] W) (hf : f ∈ C.polarization D) :
    C.homJ D f ∈ C.creation D := by
  rw [mem_polarization_iff_eigen] at hf
  rw [mem_creation_iff_eigen, ← homJ_homL, hf, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg]

/-- Mathlib's inner product is conjugate linear in the first argument. -/
def innerCore : InnerProductSpace.Core ℂ V where
  inner x y := C.h y x
  conj_inner_symm x y := C.h_conj x y
  re_inner_nonneg x := by
    change 0 ≤ (C.h x x).re
    by_cases hx : x = 0
    · simp [hx, h]
    · exact (C.h_pos hx).le
  add_left x y z := by unfold h; rw [map_add, map_add]
  smul_left x y a := by
    unfold h
    rw [map_smulₛₗ, LinearMap.BilinForm.smul_right]
  definite x hx := by
    by_contra hn
    have hp := C.h_pos hn
    rw [hx, zero_re] at hp
    exact lt_irrefl _ hp

variable [FiniteDimensional ℂ V]

/-- A trace formula without any ambient norm or inner product instance. -/
theorem exists_trace_basis :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ A : Module.End ℂ V, LinearMap.trace ℂ V A = ∑ i, C.h (A (b i)) (b i) := by
  letI : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ V _ _ _ C.innerCore
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.innerCore.toCore
  let b := stdOrthonormalBasis ℂ V
  exact ⟨b.toBasis, fun A ↦ A.trace_eq_sum_inner b⟩

/-- Transposing an endomorphism with the bilinear form preserves its trace. -/
theorem trace_bilAdjoint (A : Module.End ℂ V) :
    LinearMap.trace ℂ V (C.bilAdjoint C A) = LinearMap.trace ℂ V A := by
  let e := C.B.flip.toDual C.nondegenerate.flip
  change LinearMap.trace ℂ V (e.symm.conj A.dualMap) = _
  rw [LinearMap.trace_conj', LinearMap.dualMap_def, LinearMap.trace_transpose']

/-- The signed trace pairing of §4.2. The factor d belongs to the domain of
the Hom space, which is the target of theta lifting. -/
def homB : LinearMap.BilinForm ℂ (V →ₗ[ℂ] W) where
  toFun f := C.d • ((LinearMap.trace ℂ V).comp (LinearMap.llcomp ℂ V W V (C.bilAdjoint D f)))
  map_add' f g := by rw [map_add, map_add, LinearMap.comp_add, smul_add]
  map_smul' a f := by rw [map_smul, map_smul, LinearMap.comp_smul, smul_comm, RingHom.id_apply]

theorem homB_apply (f g : V →ₗ[ℂ] W) :
    C.homB D f g = C.d * LinearMap.trace ℂ V ((C.bilAdjoint D f).comp g) := rfl

theorem homB_swap (hd : C.IsHoweDual D) (f g : V →ₗ[ℂ] W) :
    C.homB D g f = -C.homB D f g := by
  have ha : C.bilAdjoint C ((C.bilAdjoint D g).comp f) = -((C.bilAdjoint D f).comp g) := by
    symm
    apply C.bilAdjoint_unique
    intro x y
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_neg,
      C.bilAdjoint_spec_left D hd, C.bilAdjoint_spec]
  rw [homB_apply, homB_apply, ← C.trace_bilAdjoint ((C.bilAdjoint D g).comp f), ha,
    map_neg, mul_neg]

theorem homB_homL (f g : V →ₗ[ℂ] W) :
    C.homB D (C.homL D f) (C.homL D g) = C.homB D f g := by
  have hf : (C.bilAdjoint D (C.homL D f)).comp (C.homL D g) =
      C.L.comp (C.d • (((C.bilAdjoint D f).comp g).comp C.L)) := by
    ext y
    apply C.form_ext_right
    intro x
    rw [LinearMap.comp_apply, C.bilAdjoint_spec, homL_apply, homL_apply, D.B_L,
      ← C.bilAdjoint_spec, C.L_move, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, map_smul, LinearMap.BilinForm.smul_right]
  have hg : (C.d • (((C.bilAdjoint D f).comp g).comp C.L)).comp C.L =
      (C.bilAdjoint D f).comp g := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, C.L_sq, map_smul,
      smul_smul, C.d_sq, one_smul]
  rw [homB_apply, homB_apply, hf, LinearMap.trace_comp_comm', hg]

/-- Both polarizations are isotropic for the trace pairing. -/
theorem homB_zero_of_eigen (a : ℂ) (ha : a * a = -1) (f g : V →ₗ[ℂ] W)
    (hf : C.homL D f = a • f) (hg : C.homL D g = a • g) : C.homB D f g = 0 := by
  have he := C.homB_homL D f g
  rw [hf, hg, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
    ← mul_assoc, ha, neg_one_mul] at he
  have hz : (2 : ℂ) * C.homB D f g = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr he.symm
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

/-- Diagonal entries of (L f)* (J g), in the positive Hermitian form on V.
The sign d in each entry explains the correction to the original trace. -/
theorem hom_trace_entry (f g : V →ₗ[ℂ] W) (x : V) :
    C.h (C.bilAdjoint D (C.homL D f) (C.homJ D g x)) x =
      C.d * D.h (f (C.J x)) (g (C.J x)) := by
  unfold h
  have hmove (u v : V) : C.B u (C.L v) = C.d * C.B (C.L u) v := by
    rw [C.L_move, ← mul_assoc, C.d_sq, one_mul]
  rw [C.B_swap (C.J x), hmove, C.bilAdjoint_spec,
    homL_apply, C.L_sq, map_smul, map_smul, homJ_apply,
    LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  calc
    _ = (C.ε * C.ε) * (C.d * C.d) *
        (C.d * D.B (D.L (f (C.J x))) (D.J (g (C.J x)))) := by ring
    _ = _ := by rw [C.ε_sq, C.d_sq, one_mul, one_mul]

/-- The inner product on Hom induced by the corrected trace pairing is
a sum of the target inner products over a basis of V. -/
theorem exists_homB_sum :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ f g : V →ₗ[ℂ] W, C.homB D (C.homL D f) (C.homJ D g) =
        ∑ i, D.h (f (C.J (b i))) (g (C.J (b i))) := by
  obtain ⟨b, hb⟩ := C.exists_trace_basis
  refine ⟨b, fun f g ↦ ?_⟩
  rw [homB_apply, hb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, C.hom_trace_entry, ← mul_assoc, C.d_sq, one_mul]

theorem homB_pos (f : V →ₗ[ℂ] W) (hf : f ≠ 0) :
    0 < (C.homB D (C.homL D f) (C.homJ D f)).re := by
  obtain ⟨b, hb⟩ := C.exists_homB_sum D
  have hn : ∃ i, f (C.J (b i)) ≠ 0 := by
    by_contra! hzero
    have hall : f.comp C.J = 0 := by
      apply b.ext
      intro i
      exact hzero i
    apply hf
    ext x
    obtain ⟨u, rfl⟩ := C.J_surjective x
    exact DFunLike.congr_fun hall u
  rw [hb, Complex.re_sum]
  apply Finset.sum_pos'
  · intro i _
    by_cases hx : f (C.J (b i)) = 0
    · simp [hx, h]
    · exact (D.h_pos hx).le
  · obtain ⟨i, hi⟩ := hn
    exact ⟨i, Finset.mem_univ _, D.h_pos hi⟩

/-- With central character exp(i t), the commutator scalar for x and J x
has positive real part on the nonzero creation vectors. -/
theorem creation_central_pos (f : V →ₗ[ℂ] W) (hX : f ∈ C.creation D) (hf : f ≠ 0) :
    0 < (2 * I * C.homB D f (C.homJ D f)).re := by
  have hp := C.homB_pos D f hf
  rw [(C.mem_creation_iff_eigen D f).mp hX, LinearMap.BilinForm.smul_left] at hp
  rw [mul_assoc, two_mul, Complex.add_re]
  exact add_pos hp hp

/-- The same commutator has the opposite sign on the annihilation polarization. -/
theorem polarization_central_neg (f : V →ₗ[ℂ] W) (hX : f ∈ C.polarization D) (hf : f ≠ 0) :
    (2 * I * C.homB D f (C.homJ D f)).re < 0 := by
  have hp := C.homB_pos D f hf
  rw [(C.mem_polarization_iff_eigen D f).mp hX, LinearMap.BilinForm.smul_left,
    neg_mul, Complex.neg_re, neg_pos] at hp
  rw [mul_assoc, two_mul, Complex.add_re]
  exact add_neg hp hp

open scoped InnerProductSpace in
/-- On a common invariant inner product domain, the adjoint relation and
the commutator for §6.1 rule out a vacuum in the kernel of any nonzero
creation operator. Completeness of this domain is unnecessary. -/
theorem creation_action_kernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] Module.End ℂ H)
    (hunit : ∀ x v w, ⟪v, ρ x w⟫_ℂ = -⟪ρ (C.homJ D x) v, w⟫_ℂ)
    (hcomm : ∀ x y v, ρ x (ρ y v) - ρ y (ρ x v) = (2 * I * C.homB D x y) • v)
    (f : V →ₗ[ℂ] W) (hX : f ∈ C.creation D) (hf : f ≠ 0)
    (v : H) (hv : ρ f v = 0) : v = 0 := by
  by_contra hv0
  have hp : 0 < ((2 * I * C.homB D f (C.homJ D f)) * ⟪v, v⟫_ℂ).re := by
    rw [Complex.mul_re, show (⟪v, v⟫_ℂ).im = 0 from inner_self_im (𝕜 := ℂ) v,
      mul_zero, sub_zero]
    exact mul_pos (C.creation_central_pos D f hX hf) ((re_inner_self_pos (𝕜 := ℂ)).mpr hv0)
  have hrel := hcomm f (C.homJ D f) v
  rw [hv, map_zero, sub_zero] at hrel
  have he := hunit f v (ρ (C.homJ D f) v)
  rw [hrel, inner_smul_right] at he
  rw [he, Complex.neg_re, neg_pos] at hp
  exact (not_lt.mpr (inner_self_nonneg (𝕜 := ℂ))) hp

/-- With the unsigned trace, the original formula is negative definite
in the cases d = -1. -/
theorem unsigned_trace_neg (hd : C.d = -1) (f : V →ₗ[ℂ] W) (hf : f ≠ 0) :
    (LinearMap.trace ℂ V ((C.bilAdjoint D (C.homL D f)).comp (C.homJ D f))).re < 0 := by
  have hp := C.homB_pos D f hf
  rwa [homB_apply, hd, neg_one_mul, Complex.neg_re, neg_pos] at hp

theorem homB_homJ (hd : C.IsHoweDual D) (f g : V →ₗ[ℂ] W) :
    C.homB D (C.homJ D f) (C.homJ D g) = conj (C.homB D f g) := by
  obtain ⟨b, hb⟩ := C.exists_homB_sum D
  have hconj (a b' : V →ₗ[ℂ] W) :
      conj (C.homB D (C.homL D a) (C.homJ D b')) =
        C.homB D (C.homL D b') (C.homJ D a) := by
    rw [hb, hb, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ D.h_conj _ _
  specialize hconj (C.homL D f) (C.homJ D g)
  rw [homL_sq C D hd, homJ_sq C D hd, LinearMap.BilinForm.neg_left, map_neg, homJ_homL,
    homB_homL, homB_swap C D hd (C.homJ D f), neg_inj] at hconj
  exact hconj.symm

/-- The corrected Howe space is itself a classical space of type C. -/
def howeSpace (hd : C.IsHoweDual D) : ClassicalSpace (V →ₗ[ℂ] W) where
  ε := -1
  d := -1
  ε_sq := neg_one_mul _ |>.trans (neg_neg _)
  d_sq := neg_one_mul _ |>.trans (neg_neg _)
  B := C.homB D
  J := C.homJ D
  L := C.homL D
  B_swap f g := by rw [homB_swap C D hd, neg_one_mul]
  J_sq f := by rw [C.homJ_sq D hd, neg_one_mul, neg_neg, one_smul]
  L_sq f := by rw [C.homL_sq D hd, neg_one_smul]
  B_J := C.homB_homJ D hd
  B_L := C.homB_homL D
  comm := C.homJ_homL D
  pos := C.homB_pos D

private theorem orthogonal_iff_eigen (hd : C.IsHoweDual D)
    (a : ℂ) (ha : a * a = -1) (f : V →ₗ[ℂ] W) :
    (∀ g, C.homL D g = a • g → C.homB D g f = 0) ↔ C.homL D f = a • f := by
  constructor
  · intro hf
    apply sub_eq_zero.mp
    apply (C.howeSpace D hd).nondegenerate.2
    intro g
    have hg : C.homL D (C.homL D g + a • g) = a • (C.homL D g + a • g) := by
      rw [map_add, homL_sq C D hd, map_smul, smul_add, smul_smul, ha, neg_one_smul,
        add_comm]
    specialize hf _ hg
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left] at hf
    have he := C.homB_homL D (C.homL D g) f
    rw [homL_sq C D hd, LinearMap.BilinForm.neg_left] at he
    change C.homB D g (C.homL D f - a • f) = 0
    rw [map_sub, LinearMap.BilinForm.smul_right, neg_eq_iff_eq_neg.mp he,
      sub_eq_add_neg, ← neg_add, hf, neg_zero]
  · exact fun hf g hg ↦ C.homB_zero_of_eigen D a ha g f hg hf

/-- The annihilation subspace is Lagrangian for the corrected trace form. -/
theorem orthogonal_polarization (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    (∀ g ∈ C.polarization D, C.homB D g f = 0) ↔ f ∈ C.polarization D := by
  simp only [C.mem_polarization_iff_eigen]
  exact C.orthogonal_iff_eigen D hd (-I) (by rw [neg_mul_neg, I_mul_I]) f

/-- The creation subspace is the complementary Lagrangian. -/
theorem orthogonal_creation (hd : C.IsHoweDual D) (f : V →ₗ[ℂ] W) :
    (∀ g ∈ C.creation D, C.homB D g f = 0) ↔ f ∈ C.creation D := by
  simp only [C.mem_creation_iff_eigen]
  exact C.orthogonal_iff_eigen D hd I I_mul_I f

end BMSZ.ClassicalSpace
