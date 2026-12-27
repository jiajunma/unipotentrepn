import CombUnipotent.Classical.HoweSwap
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Graded descent of the two moment maps

For a map f with nondegenerate image, the bilinear adjoint restricts to
an isomorphism from the image of f onto the image of the left moment.
In the corrected polarization this isomorphism preserves the grading.
We use the kernel ends of Jordan chains to read the signs in (9.13).
-/

noncomputable section

open LinearMap Module.End

namespace BMSZ.ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (C : ClassicalSpace V) (D : ClassicalSpace W)

/-- Kernel ends of chains of length at least n + 1 in grade a. -/
def kernelEnd (e : Module.End ℂ V) (n : ℕ) (a : ℂ) : Submodule ℂ V :=
  ker e ⊓ eigenspace C.S a ⊓ range (e ^ n)

theorem mem_kernelEnd (e : Module.End ℂ V) (n : ℕ) (a : ℂ) (x : V) :
    x ∈ C.kernelEnd e n a ↔ e x = 0 ∧ C.S x = a • x ∧ ∃ u, (e ^ n) u = x := by
  simp only [kernelEnd, Submodule.mem_inf, mem_ker, mem_eigenspace_iff, mem_range, and_assoc]

theorem kernelEnd_zero (e : Module.End ℂ V) (a : ℂ) :
    C.kernelEnd e 0 a = ker e ⊓ eigenspace C.S a := by
  ext x
  simp [C.mem_kernelEnd]

theorem kernelEnd_succ_le (e : Module.End ℂ V) (n : ℕ) (a : ℂ) :
    C.kernelEnd e (n + 1) a ≤ C.kernelEnd e n a := by
  intro x hx
  rw [C.mem_kernelEnd] at hx ⊢
  obtain ⟨he, hs, u, hu⟩ := hx
  exact ⟨he, hs, e u, by rwa [pow_succ, mul_apply_eq_comp] at hu⟩

/-- Grade a of the quotient P_{n+1}(e). Index zero counts length-one chains. -/
abbrev kernelEndPiece (e : Module.End ℂ V) (n : ℕ) (a : ℂ) :=
  C.kernelEnd e n a ⧸ (C.kernelEnd e (n + 1) a).comap (C.kernelEnd e n a).subtype

section Forward

variable [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] W)

theorem kernelEndPiece_add_finrank (e : Module.End ℂ V) (n : ℕ) (a : ℂ) :
    Module.finrank ℂ (C.kernelEndPiece e n a) + Module.finrank ℂ (C.kernelEnd e (n + 1) a) =
      Module.finrank ℂ (C.kernelEnd e n a) := by
  rw [← (Submodule.comapSubtypeEquivOfLe (C.kernelEnd_succ_le e n a)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- Nondegenerate image is precisely the kernel hypothesis of descent. -/
theorem range_nondegenerate_iff :
    (D.B.restrict (range f)).Nondegenerate ↔ ker f = ker (C.momentLeft D f) := by
  constructor
  · intro h
    ext x
    rw [mem_ker, mem_ker]
    change f x = 0 ↔ C.bilAdjoint D f (f x) = 0
    refine ⟨fun hx ↦ by rw [hx, map_zero], fun hx ↦ ?_⟩
    have hz : f.rangeRestrict x = 0 := by
      apply h.2
      rintro ⟨y, u, rfl⟩
      change D.B (f u) (f x) = 0
      rw [← C.bilAdjoint_spec, hx, map_zero]
    exact congrArg Subtype.val hz
  · intro h
    have hr : ∀ y : range f, (∀ x : range f, D.B x y = 0) → y = 0 := by
      rintro ⟨y, v, rfl⟩ hy
      apply Subtype.ext
      change f v = 0
      rw [← mem_ker, h, mem_ker]
      apply C.form_ext_right
      intro x
      change C.B x (C.bilAdjoint D f (f v)) = C.B x 0
      rw [C.bilAdjoint_spec, map_zero]
      exact hy (f.rangeRestrict x)
    refine ⟨fun x hx ↦ hr x fun y ↦ ?_, hr⟩
    rw [D.B_swap, show D.B x y = 0 from hx y, mul_zero]

/-- The adjoint is injective on the image of f. -/
theorem bilAdjoint_injOn_range (hk : ker f = ker (C.momentLeft D f)) :
    Set.InjOn (C.bilAdjoint D f) (range f) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  rw [← sub_eq_zero, ← map_sub, ← mem_ker, hk, mem_ker, map_sub, sub_eq_zero]
  exact h

/-- The orthogonal projection onto the image can be characterized by equality
of the adjoints. Only the domain of f needs to be finite dimensional. -/
theorem exists_range_projection (hk : ker f = ker (C.momentLeft D f)) (y : W) :
    ∃ x, C.bilAdjoint D f (f x) = C.bilAdjoint D f y := by
  have h := (C.range_nondegenerate_iff D f).mpr hk
  let B := (D.B.restrict (range f)).flip
  let l := (D.B.flip y).domRestrict (range f)
  let z := (B.toDual h.flip).symm l
  have hz : C.bilAdjoint D f z = C.bilAdjoint D f y := by
    apply C.form_ext_right
    intro u
    rw [C.bilAdjoint_spec, C.bilAdjoint_spec]
    exact BilinForm.apply_toDual_symm_apply (B := B) (hB := h.flip) l (f.rangeRestrict u)
  obtain ⟨x, hx⟩ := z.property
  exact ⟨x, by rw [hx, hz]⟩

theorem isCompl_range_ker_bilAdjoint (hk : ker f = ker (C.momentLeft D f)) :
    IsCompl (range f) (ker (C.bilAdjoint D f)) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro y hy hy'
    exact C.bilAdjoint_injOn_range D f hk hy (Submodule.zero_mem _) <|
      (mem_ker.mp hy').trans (map_zero _).symm
  · rw [Submodule.codisjoint_iff_exists_add_eq]
    intro y
    obtain ⟨x, hx⟩ := C.exists_range_projection D f hk y
    exact ⟨f x, y - f x, ⟨x, rfl⟩, mem_ker.mpr (by rw [map_sub, hx, sub_self]),
      add_sub_cancel _ _⟩

/-- The adjoint realizes the isomorphism of images used in Lemma 9.2. -/
def descentEquiv (hk : ker f = ker (C.momentLeft D f)) :
    range f ≃ₗ[ℂ] range (C.momentLeft D f) := by
  let A := (C.bilAdjoint D f).domRestrict (range f)
  have hA : ∀ y, A y ∈ range (C.momentLeft D f) := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  apply LinearEquiv.ofBijective (A.codRestrict _ hA)
  constructor
  · intro x y h
    exact Subtype.ext (C.bilAdjoint_injOn_range D f hk x.property y.property
      (congrArg Subtype.val h))
  · rintro ⟨y, x, rfl⟩
    exact ⟨f.rangeRestrict x, rfl⟩

theorem descentEquiv_apply (hk : ker f = ker (C.momentLeft D f)) (y : range f) :
    (C.descentEquiv D f hk y : V) = C.bilAdjoint D f y := rfl

theorem bilAdjoint_intertwine (y : W) :
    C.bilAdjoint D f (C.momentRight D f y) = C.momentLeft D f (C.bilAdjoint D f y) := rfl

theorem bilAdjoint_intertwine_pow (n : ℕ) (y : W) :
    C.bilAdjoint D f ((C.momentRight D f ^ n) y) =
      (C.momentLeft D f ^ n) (C.bilAdjoint D f y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      C.bilAdjoint_intertwine, ih]

theorem momentRight_pow_apply (n : ℕ) (x : V) :
    (C.momentRight D f ^ n) (f x) = f ((C.momentLeft D f ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
    rfl

/-- The two moments are simultaneously nilpotent, even for degenerate image. -/
theorem isNilpotent_momentLeft_iff :
    IsNilpotent (C.momentLeft D f) ↔ IsNilpotent (C.momentRight D f) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    ext y
    rw [pow_succ, mul_apply_eq_comp]
    change (C.momentRight D f ^ n) (f (C.bilAdjoint D f y)) = 0
    rw [C.momentRight_pow_apply, hn, LinearMap.zero_apply, map_zero]
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    ext x
    rw [pow_succ, mul_apply_eq_comp]
    change (C.momentLeft D f ^ n) (C.bilAdjoint D f (f x)) = 0
    rw [← C.bilAdjoint_intertwine_pow, hn, LinearMap.zero_apply, map_zero]

theorem momentRight_mem_range (y : W) : C.momentRight D f y ∈ range f :=
  ⟨C.bilAdjoint D f y, rfl⟩

theorem descentEquiv_intertwine (hk : ker f = ker (C.momentLeft D f)) (y : range f) :
    (C.descentEquiv D f hk ⟨C.momentRight D f y, C.momentRight_mem_range D f y⟩ : V) =
      C.momentLeft D f (C.descentEquiv D f hk y) := rfl

omit [FiniteDimensional ℂ V] in
theorem grading_mem_range (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    {y : W} (hy : y ∈ range f) : D.S y ∈ range f := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨-C.S x, by rw [map_neg, (C.mem_polarization_iff D hd f).mp hf]⟩

theorem descentEquiv_grading (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (y : range f) :
    (C.descentEquiv D f hk ⟨D.S y, C.grading_mem_range D f hd hf y.property⟩ : V) =
      C.S (C.descentEquiv D f hk y) :=
  ((C.mem_polarization_iff_adjoint D hd f).mp hf y).symm

theorem bilAdjoint_mem_grade_iff (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (a : ℂ) {y : W} (hy : y ∈ range f) :
    C.bilAdjoint D f y ∈ eigenspace C.S a ↔ y ∈ eigenspace D.S a := by
  rw [mem_eigenspace_iff, mem_eigenspace_iff, (C.mem_polarization_iff_adjoint D hd f).mp hf,
    ← map_smul]
  exact ⟨C.bilAdjoint_injOn_range D f hk (C.grading_mem_range D f hd hf hy)
    ((range f).smul_mem a hy), congrArg _⟩

/-- Restrict descent to corresponding subspaces of the two images. -/
private def descentSubspaceEquiv (hk : ker f = ker (C.momentLeft D f))
    (R : Submodule ℂ W) (T : Submodule ℂ V) (ht : T ≤ range (C.momentLeft D f))
    (h : ∀ y ∈ range f, C.bilAdjoint D f y ∈ T ↔ y ∈ R) :
    ↥(R ⊓ range f) ≃ₗ[ℂ] T := by
  let A := (C.bilAdjoint D f).domRestrict (R ⊓ range f)
  have hA : ∀ y, A y ∈ T := fun y ↦ (h _ y.property.2).mpr y.property.1
  apply LinearEquiv.ofBijective (A.codRestrict _ hA)
  constructor
  · intro x y hxy
    exact Subtype.ext (C.bilAdjoint_injOn_range D f hk x.property.2 y.property.2
      (congrArg Subtype.val hxy))
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := ht hy
    have hx : f x ∈ range f := ⟨x, rfl⟩
    exact ⟨⟨f x, (h _ hx).mp hy, hx⟩, rfl⟩

/-- The image of f and the image of the left moment have the same signature. -/
def descentGradeEquiv (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (a : ℂ) :
    ↥(eigenspace D.S a ⊓ range f) ≃ₗ[ℂ] ↥(eigenspace C.S a ⊓ range (C.momentLeft D f)) := by
  apply C.descentSubspaceEquiv D f hk _ _ inf_le_right
  intro y hy
  have hm : C.bilAdjoint D f y ∈ range (C.momentLeft D f) :=
    (C.descentEquiv D f hk ⟨y, hy⟩).property
  rw [Submodule.mem_inf, and_iff_left hm, C.bilAdjoint_mem_grade_iff D f hd hf hk a hy]

/-- Kernel ends in the image of f correspond to kernel ends one step deeper
in the left moment, with exactly the same eigenvalue of the grading. -/
theorem mem_kernelEnd_succ_iff (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (n : ℕ) (a : ℂ) {y : W} (hy : y ∈ range f) :
    C.bilAdjoint D f y ∈ C.kernelEnd (C.momentLeft D f) (n + 1) a ↔
      y ∈ D.kernelEnd (C.momentRight D f) n a := by
  rw [C.mem_kernelEnd, D.mem_kernelEnd, ← C.bilAdjoint_intertwine,
    (C.mem_polarization_iff_adjoint D hd f).mp hf]
  have hi := C.bilAdjoint_injOn_range D f hk
  constructor
  · rintro ⟨he, hs, x, hx⟩
    refine ⟨hi (C.momentRight_mem_range D f y) (Submodule.zero_mem _)
      (he.trans (map_zero _).symm), hi (C.grading_mem_range D f hd hf hy)
      ((range f).smul_mem a hy) (hs.trans (map_smul _ _ _).symm), f x, ?_⟩
    rw [C.momentRight_pow_apply]
    apply hi ⟨_, rfl⟩ hy
    rwa [pow_succ', mul_apply_eq_comp] at hx
  · rintro ⟨he, hs, z, hz⟩
    obtain ⟨x, hx⟩ := C.exists_range_projection D f hk z
    refine ⟨by rw [he, map_zero], by rw [hs, map_smul], x, ?_⟩
    rw [pow_succ, mul_apply_eq_comp, ← hz, C.bilAdjoint_intertwine_pow, ← hx]
    rfl

/-- Any kernel end of positive depth is already in the image of f. -/
theorem kernelEnd_succ_le_range (n : ℕ) (a : ℂ) :
    D.kernelEnd (C.momentRight D f) (n + 1) a ≤ range f := by
  intro y hy
  obtain ⟨_, _, z, rfl⟩ := (D.mem_kernelEnd _ _ _ _).mp hy
  rw [pow_succ', mul_apply_eq_comp]
  exact C.momentRight_mem_range D f _

/-- The complete graded kernel filtration in the image of f. -/
def kernelEndEquiv (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (n : ℕ) (a : ℂ) :
    ↥(D.kernelEnd (C.momentRight D f) n a ⊓ range f) ≃ₗ[ℂ]
      C.kernelEnd (C.momentLeft D f) (n + 1) a := by
  refine C.descentSubspaceEquiv D f hk _ _ ?_
    (fun _ hy ↦ C.mem_kernelEnd_succ_iff D f hd hf hk n a hy)
  intro y hy
  obtain ⟨_, _, x, hx⟩ := (C.mem_kernelEnd _ _ _ _).mp hy
  rw [pow_succ', mul_apply_eq_comp] at hx
  exact ⟨_, hx⟩

theorem kernelEndEquiv_apply (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (n : ℕ) (a : ℂ)
    (y : ↥(D.kernelEnd (C.momentRight D f) n a ⊓ range f)) :
    (C.kernelEndEquiv D f hd hf hk n a y : V) = C.bilAdjoint D f y := rfl

/-- In positive depth the image qualifier can be dropped from the filtration. -/
def kernelEndSuccEquiv (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (n : ℕ) (a : ℂ) :
    D.kernelEnd (C.momentRight D f) (n + 1) a ≃ₗ[ℂ]
      C.kernelEnd (C.momentLeft D f) (n + 2) a :=
  (LinearEquiv.ofEq _ _ (inf_eq_left.mpr (C.kernelEnd_succ_le_range D f n a)).symm).trans
    (C.kernelEndEquiv D f hd hf hk (n + 1) a)

/-- Actual graded quotients P_{n+2}(e') ≃ P_{n+3}(e). No restriction on chain
lengths beyond the omitted length-one row, and no nilpotence assumption. -/
def kernelEndPieceEquiv (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (n : ℕ) (a : ℂ) :
    D.kernelEndPiece (C.momentRight D f) (n + 1) a ≃ₗ[ℂ]
      C.kernelEndPiece (C.momentLeft D f) (n + 2) a := by
  let E := C.kernelEndSuccEquiv D f hd hf hk n a
  apply Submodule.Quotient.equiv _ _ E
  ext x
  obtain ⟨y, rfl⟩ := E.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact (C.mem_kernelEnd_succ_iff D f hd hf hk (n + 2) a
    (C.kernelEnd_succ_le_range D f n a y.property)).symm

theorem kernelEndPiece_finrank (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (n : ℕ) (a : ℂ) :
    Module.finrank ℂ (D.kernelEndPiece (C.momentRight D f) (n + 1) a) =
      Module.finrank ℂ (C.kernelEndPiece (C.momentLeft D f) (n + 2) a) :=
  (C.kernelEndPieceEquiv D f hd hf hk n a).finrank_eq

section FirstRow

variable [FiniteDimensional ℂ W]

/-- Projection onto the image of f preserves each grade and every subspace
containing the kernel of the adjoint. Apply this to W and to the right kernel. -/
private theorem finrank_grade_split (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (a : ℂ) (R : Submodule ℂ W)
    (hr : ker (C.bilAdjoint D f) ≤ R) :
    Module.finrank ℂ ↥(R ⊓ eigenspace D.S a) =
      Module.finrank ℂ ↥(R ⊓ eigenspace D.S a ⊓ range f) +
      Module.finrank ℂ ↥(ker (C.bilAdjoint D f) ⊓ eigenspace D.S a) := by
  let P := R ⊓ eigenspace D.S a ⊓ range f
  let Q := ker (C.bilAdjoint D f) ⊓ eigenspace D.S a
  have hdj : Disjoint P Q :=
    (C.isCompl_range_ker_bilAdjoint D f hk).disjoint.mono inf_le_right inf_le_left
  have hsup : P ⊔ Q = R ⊓ eigenspace D.S a := by
    refine le_antisymm (sup_le inf_le_left (inf_le_inf_right _ hr)) ?_
    rintro y ⟨hy, hs⟩
    obtain ⟨x, hx⟩ := C.exists_range_projection D f hk y
    have hz : f x ∈ eigenspace D.S a := by
      apply (C.bilAdjoint_mem_grade_iff D f hd hf hk a ⟨x, rfl⟩).mp
      rw [hx, mem_eigenspace_iff, (C.mem_polarization_iff_adjoint D hd f).mp hf,
        mem_eigenspace_iff.mp hs, map_smul]
    have ht : y - f x ∈ ker (C.bilAdjoint D f) := mem_ker.mpr (by rw [map_sub, hx, sub_self])
    have hu : f x ∈ R := by simpa only [sub_sub_cancel] using R.sub_mem hy (hr ht)
    exact Submodule.mem_sup.mpr ⟨f x, ⟨⟨hu, hz⟩, x, rfl⟩, y - f x,
      ⟨ht, (eigenspace D.S a).sub_mem hs hz⟩, add_sub_cancel _ _⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rw [hsup, hdj.eq_bot, finrank_bot, add_zero] at h
  exact h

/-- Grade by grade, the remainder in (9.14) is the kernel of the adjoint. -/
theorem descent_grade_finrank (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (a : ℂ) :
    Module.finrank ℂ (eigenspace D.S a) =
      Module.finrank ℂ ↥(eigenspace C.S a ⊓ range (C.momentLeft D f)) +
      Module.finrank ℂ ↥(ker (C.bilAdjoint D f) ⊓ eigenspace D.S a) := by
  have h := C.finrank_grade_split D f hd hf hk a ⊤ le_top
  rwa [top_inf_eq, (C.descentGradeEquiv D f hd hf hk a).finrank_eq] at h

/-- The length-one row also receives exactly the graded kernel of the adjoint. -/
theorem kernelEndPiece_zero_finrank (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (a : ℂ) :
    Module.finrank ℂ (D.kernelEndPiece (C.momentRight D f) 0 a) =
      Module.finrank ℂ (C.kernelEndPiece (C.momentLeft D f) 1 a) +
      Module.finrank ℂ ↥(ker (C.bilAdjoint D f) ⊓ eigenspace D.S a) := by
  have hr : ker (C.bilAdjoint D f) ≤ ker (C.momentRight D f) := by
    intro y hy
    change f (C.bilAdjoint D f y) = 0
    rw [mem_ker.mp hy, map_zero]
  have h := C.finrank_grade_split D f hd hf hk a _ hr
  rw [← D.kernelEnd_zero, (C.kernelEndEquiv D f hd hf hk 0 a).finrank_eq] at h
  apply add_right_cancel (b := Module.finrank ℂ (D.kernelEnd (C.momentRight D f) 1 a))
  rw [D.kernelEndPiece_add_finrank _ 0, h, add_right_comm,
    (C.kernelEndSuccEquiv D f hd hf hk 0 a).finrank_eq, C.kernelEndPiece_add_finrank _ 1]

/-- Graded descent (9.13), including the signature difference in the first row.
Set a = 1 and a = -1 to obtain the two columns, in that order. -/
theorem descent_multiplicity (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hn : (D.B.restrict (range f)).Nondegenerate) (n : ℕ) (a : ℂ) :
    Module.finrank ℂ (D.kernelEndPiece (C.momentRight D f) n a) =
      Module.finrank ℂ (C.kernelEndPiece (C.momentLeft D f) (n + 1) a) +
        if n = 0 then Module.finrank ℂ (eigenspace D.S a) -
          Module.finrank ℂ ↥(eigenspace C.S a ⊓ range (C.momentLeft D f))
        else 0 := by
  have hk := (C.range_nondegenerate_iff D f).mp hn
  cases n with
  | zero =>
    rw [ite_eq_left rfl, C.descent_grade_finrank D f hd hf hk, Nat.add_sub_cancel_left]
    exact C.kernelEndPiece_zero_finrank D f hd hf hk a
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _), add_zero]
    exact C.kernelEndPiece_finrank D f hd hf hk n a

end FirstRow

end Forward

section Quotient

variable {e : Module.End ℂ V} (hg : e ∈ C.g)

/-- The form on V/ker e used to reconstruct a map with left moment e.
Skew-adjointness makes the first variable well defined modulo the kernel. -/
def quotientForm : LinearMap.BilinForm ℂ (V ⧸ ker e) := by
  let E := (range e).subtype.comp e.quotKerEquivRange.toLinearMap
  let F := (LinearMap.comp (LinearMap.flip C.B) E).flip
  refine (ker e).liftQ F ?_
  intro x hx
  rw [mem_ker]
  apply LinearMap.ext
  intro y
  obtain ⟨u, rfl⟩ := (ker e).mkQ_surjective y
  change C.B x (e u) = 0
  simpa only [mem_ker.mp hx, BilinForm.zero_left, zero_add] using hg x u

theorem quotientForm_apply (x y : V) :
    C.quotientForm hg ((ker e).mkQ x) ((ker e).mkQ y) = C.B x (e y) := rfl

theorem quotientForm_swap (x y : V ⧸ ker e) :
    C.quotientForm hg y x = -C.ε * C.quotientForm hg x y := by
  obtain ⟨u, rfl⟩ := (ker e).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (ker e).mkQ_surjective y
  rw [C.quotientForm_apply, C.quotientForm_apply, C.B_swap (e u),
    add_eq_zero_iff_eq_neg.mp (hg u v), mul_neg, neg_mul]

theorem quotientForm_nondegenerate : (C.quotientForm hg).Nondegenerate := by
  have hr : ∀ y, (∀ x, C.quotientForm hg x y = 0) → y = 0 := by
    intro y hy
    obtain ⟨u, rfl⟩ := (ker e).mkQ_surjective y
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [mem_ker]
    exact C.nondegenerate.2 _ (fun x ↦ hy ((ker e).mkQ x))
  refine ⟨fun x hx ↦ hr x fun y ↦ ?_, hr⟩
  rw [C.quotientForm_swap hg x y, hx y, mul_zero]

variable {e : Module.End ℂ V} (he : e ∈ C.p)

/-- The graded case uses the same bilinear form as the full moment map. -/
def descentForm : LinearMap.BilinForm ℂ (V ⧸ ker e) := C.quotientForm he.1

theorem descentForm_apply (x y : V) :
    C.descentForm he ((ker e).mkQ x) ((ker e).mkQ y) = C.B x (e y) := rfl

theorem descentForm_swap (x y : V ⧸ ker e) :
    C.descentForm he y x = -C.ε * C.descentForm he x y :=
  C.quotientForm_swap he.1 x y

theorem descentForm_nondegenerate : (C.descentForm he).Nondegenerate :=
  C.quotientForm_nondegenerate he.1

/-- The grading on V/ker e is the negative of the original grading. -/
def descentGrading : Module.End ℂ (V ⧸ ker e) := by
  refine (ker e).liftQ ((ker e).mkQ.comp (-C.S)) ?_
  intro x hx
  rw [mem_ker]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [mem_ker, LinearMap.neg_apply, map_neg, ← he.2 x, mem_ker.mp hx, map_zero]

theorem descentGrading_apply (x : V) :
    C.descentGrading he ((ker e).mkQ x) = (ker e).mkQ (-C.S x) := rfl

theorem descentGrading_sq (x : V ⧸ ker e) :
    C.descentGrading he (C.descentGrading he x) = x := by
  obtain ⟨u, rfl⟩ := (ker e).mkQ_surjective x
  rw [C.descentGrading_apply, C.descentGrading_apply, map_neg C.S, C.S_sq, neg_neg]

theorem descentForm_grading (x y : V ⧸ ker e) :
    C.descentForm he (C.descentGrading he x) (C.descentGrading he y) =
      -C.d * C.descentForm he x y := by
  obtain ⟨u, rfl⟩ := (ker e).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (ker e).mkQ_surjective y
  rw [C.descentGrading_apply, C.descentGrading_apply, C.descentForm_apply,
    C.descentForm_apply, map_neg e, ← he.2 v, BilinForm.neg_left, C.B_S, neg_mul]

/-- The first isomorphism theorem identifies the quotient grading with
the original grading on the image of e, without interchanging the columns. -/
theorem quotKerEquivRange_grading (x : V ⧸ ker e) :
    (e.quotKerEquivRange (C.descentGrading he x) : V) = C.S (e.quotKerEquivRange x) := by
  obtain ⟨u, rfl⟩ := (ker e).mkQ_surjective x
  change e (-C.S u) = C.S (e u)
  rw [map_neg, he.2]

/-- The two components of the naive signature are the graded dimensions
of the quotient, measured using the induced negative grading. -/
def quotientGradeEquiv (a : ℂ) :
    eigenspace (C.descentGrading he) a ≃ₗ[ℂ] ↥(eigenspace C.S a ⊓ range e) := by
  let E := (range e).subtype.comp e.quotKerEquivRange.toLinearMap
  have hi : Function.Injective E :=
    (range e).subtype_injective.comp e.quotKerEquivRange.injective
  have hm (x : V ⧸ ker e) :
      E x ∈ eigenspace C.S a ↔ x ∈ eigenspace (C.descentGrading he) a := by
    rw [mem_eigenspace_iff, mem_eigenspace_iff, ← hi.eq_iff, map_smul]
    rw [show E (C.descentGrading he x) = C.S (E x) from C.quotKerEquivRange_grading he x]
  let A := E.domRestrict (eigenspace (C.descentGrading he) a)
  have ha : ∀ x, A x ∈ eigenspace C.S a ⊓ range e :=
    fun x ↦ ⟨(hm _).mpr x.property, (e.quotKerEquivRange x).property⟩
  apply LinearEquiv.ofBijective (A.codRestrict _ ha)
  constructor
  · intro x y h
    have hx : E x = E y := congrArg (fun z : ↥(eigenspace C.S a ⊓ range e) ↦ (z : V)) h
    exact Subtype.ext (hi hx)
  · rintro ⟨y, hy, u, rfl⟩
    exact ⟨⟨(ker e).mkQ u, (hm _).mp hy⟩, rfl⟩

/-- The geometric existence problem reduces to a graded isometric embedding.
No real-structure compatibility is imposed on this complex linear map. -/
theorem exists_momentLeft_iff [FiniteDimensional ℂ V] (hd : C.IsHoweDual D) :
    (∃ f ∈ C.polarization D, C.momentLeft D f = e ∧ (D.B.restrict (range f)).Nondegenerate) ↔
    ∃ i : (V ⧸ ker e) →ₗ[ℂ] W, Function.Injective i ∧
      (∀ x y, D.B (i x) (i y) = C.descentForm he x y) ∧
      (∀ x, D.S (i x) = i (C.descentGrading he x)) := by
  constructor
  · rintro ⟨g, hg, rfl, hn⟩
    have hk := (C.range_nondegenerate_iff D g).mp hn
    let i := (ker (C.momentLeft D g)).liftQ g hk.ge
    refine ⟨i, ?_, ?_, ?_⟩
    · rw [← ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨u, rfl⟩ := (ker (C.momentLeft D g)).mkQ_surjective x
      rw [Submodule.mem_bot]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      rw [← hk]
      exact hx
    · intro x y
      obtain ⟨u, rfl⟩ := (ker (C.momentLeft D g)).mkQ_surjective x
      obtain ⟨v, rfl⟩ := (ker (C.momentLeft D g)).mkQ_surjective y
      exact (C.bilAdjoint_spec D g u (g v)).symm
    · intro x
      obtain ⟨u, rfl⟩ := (ker (C.momentLeft D g)).mkQ_surjective x
      change D.S (g u) = g (-C.S u)
      rw [map_neg, (C.mem_polarization_iff D hd g).mp hg]
  · rintro ⟨i, hi, hB, hS⟩
    let g := i.comp (ker e).mkQ
    have hm : C.momentLeft D g = e := by
      ext y
      apply C.form_ext_right
      intro x
      change C.B x (C.bilAdjoint D g (g y)) = C.B x (e y)
      rw [C.bilAdjoint_spec]
      exact hB _ _
    refine ⟨g, (C.mem_polarization_iff D hd g).mpr ?_, hm,
      (C.range_nondegenerate_iff D g).mpr ?_⟩
    · intro x
      change D.S (i ((ker e).mkQ x)) = -i ((ker e).mkQ (C.S x))
      rw [hS, C.descentGrading_apply, map_neg, map_neg]
    · rw [hm]
      ext x
      change i ((ker e).mkQ x) = 0 ↔ x ∈ ker e
      rw [← map_zero i, hi.eq_iff]
      exact Submodule.Quotient.mk_eq_zero _

end Quotient

end BMSZ.ClassicalSpace
