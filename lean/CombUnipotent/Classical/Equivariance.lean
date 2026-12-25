import CombUnipotent.Classical.HoweSwap
import CombUnipotent.Classical.RealForm

/-!
# Equivariance of the Howe space and its two moment maps

The product of the complex isometry groups preserves the signed trace form
and acts by conjugation on both moment maps in (4.13). Its real points
commute with the real structure on Hom. The product of the two complex K
groups preserves the polarization and the creation space separately.
-/

noncomputable section

namespace BMSZ.ClassicalSpace

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (C : ClassicalSpace V) (D : ClassicalSpace W)

/-- The action of GL(V) × GL(W) on Hom(V,W) by (a,b) · f = b f a⁻¹. -/
def howeAction :
    (V ≃ₗ[ℂ] V) × (W ≃ₗ[ℂ] W) →* ((V →ₗ[ℂ] W) ≃ₗ[ℂ] (V →ₗ[ℂ] W)) where
  toFun g := g.1.arrowCongr g.2
  map_one' := by ext f x; rfl
  map_mul' g h := by ext f x; rfl

variable {a : V ≃ₗ[ℂ] V} {b : W ≃ₗ[ℂ] W}

theorem howeAction_apply (f : V →ₗ[ℂ] W) (x : V) :
    howeAction (a, b) f x = b (f (a.symm x)) := rfl

/-- Composing opposite arrows cancels the action of the middle group. -/
theorem howeAction_comp (f : V →ₗ[ℂ] W) (k : W →ₗ[ℂ] V) :
    (howeAction (b, a) k).comp (howeAction (a, b) f) = a.conj (k.comp f) :=
  (LinearEquiv.arrowCongr_comp a b a f k).symm

theorem homJ_howeAction (ha : a ∈ C.realGroup) (hb : b ∈ D.realGroup) (f : V →ₗ[ℂ] W) :
    C.homJ D (howeAction (a, b) f) = howeAction (a, b) (C.homJ D f) := by
  ext x
  obtain ⟨x, rfl⟩ := a.surjective x
  rw [homJ_apply, ha.2, howeAction_apply, a.symm_apply_apply, hb.2,
    howeAction_apply, a.symm_apply_apply, homJ_apply, map_smul]

theorem homL_howeAction (ha : a ∈ C.complexK) (hb : b ∈ D.complexK) (f : V →ₗ[ℂ] W) :
    C.homL D (howeAction (a, b) f) = howeAction (a, b) (C.homL D f) := by
  ext x
  obtain ⟨x, rfl⟩ := a.surjective x
  rw [homL_apply, ha.2, howeAction_apply, a.symm_apply_apply, hb.2,
    howeAction_apply, a.symm_apply_apply, homL_apply]

theorem howeAction_mem_polarization_iff (ha : a ∈ C.complexK) (hb : b ∈ D.complexK)
    (f : V →ₗ[ℂ] W) :
    howeAction (a, b) f ∈ C.polarization D ↔ f ∈ C.polarization D := by
  rw [mem_polarization_iff_eigen, mem_polarization_iff_eigen,
    C.homL_howeAction D ha hb, ← map_smul, (howeAction (a, b)).injective.eq_iff]

theorem howeAction_mem_creation_iff (ha : a ∈ C.complexK) (hb : b ∈ D.complexK)
    (f : V →ₗ[ℂ] W) :
    howeAction (a, b) f ∈ C.creation D ↔ f ∈ C.creation D := by
  rw [mem_creation_iff_eigen, mem_creation_iff_eigen,
    C.homL_howeAction D ha hb, ← map_smul, (howeAction (a, b)).injective.eq_iff]

/-! ## Conjugation on the Cartan summands -/

theorem conj_mem_g (ha : a ∈ C.isometryGroup) {A : Module.End ℂ V} (hA : A ∈ C.g) :
    a.conj A ∈ C.g := by
  intro x y
  obtain ⟨x, rfl⟩ := a.surjective x
  obtain ⟨y, rfl⟩ := a.surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
    a.symm_apply_apply, a.symm_apply_apply, ha, ha, hA]

theorem theta_conj (ha : a ∈ C.complexK) (A : Module.End ℂ V) :
    C.theta (a.conj A) = a.conj (C.theta A) := by
  have hs := (C.mem_complexK.mp ha).2
  ext x
  obtain ⟨x, rfl⟩ := a.surjective x
  rw [theta_apply, hs, LinearEquiv.conj_apply_apply, a.symm_apply_apply, hs,
    LinearEquiv.conj_apply_apply, a.symm_apply_apply, theta_apply]

theorem conj_mem_k (ha : a ∈ C.complexK) {A : Module.End ℂ V} (hA : A ∈ C.k) :
    a.conj A ∈ C.k := by
  obtain ⟨hg, ht⟩ := C.mem_k.mp hA
  exact C.mem_k.mpr ⟨C.conj_mem_g ha.1 hg, by rw [C.theta_conj ha, ht]⟩

theorem conj_mem_p (ha : a ∈ C.complexK) {A : Module.End ℂ V} (hA : A ∈ C.p) :
    a.conj A ∈ C.p := by
  obtain ⟨hg, ht⟩ := C.mem_p.mp hA
  exact C.mem_p.mpr ⟨C.conj_mem_g ha.1 hg, by rw [C.theta_conj ha, ht, map_neg]⟩

/-! ## Adjoint, moment maps and the signed trace form -/

variable [FiniteDimensional ℂ V]

/-- Taking the bilinear adjoint exchanges the two isometries. -/
theorem bilAdjoint_howeAction (ha : a ∈ C.isometryGroup) (hb : b ∈ D.isometryGroup)
    (f : V →ₗ[ℂ] W) :
    C.bilAdjoint D (howeAction (a, b) f) = howeAction (b, a) (C.bilAdjoint D f) := by
  symm
  apply C.bilAdjoint_unique
  intro x y
  obtain ⟨x, rfl⟩ := a.surjective x
  obtain ⟨y, rfl⟩ := b.surjective y
  rw [howeAction_apply, howeAction_apply, a.symm_apply_apply, b.symm_apply_apply,
    hb, ha, C.bilAdjoint_spec]

/-- The first moment map transforms by conjugation on V alone. -/
theorem momentLeft_howeAction (ha : a ∈ C.isometryGroup) (hb : b ∈ D.isometryGroup)
    (f : V →ₗ[ℂ] W) :
    C.momentLeft D (howeAction (a, b) f) = a.conj (C.momentLeft D f) := by
  rw [momentLeft, C.bilAdjoint_howeAction D ha hb, howeAction_comp, momentLeft]

/-- The second moment map transforms by conjugation on W alone. -/
theorem momentRight_howeAction (ha : a ∈ C.isometryGroup) (hb : b ∈ D.isometryGroup)
    (f : V →ₗ[ℂ] W) :
    C.momentRight D (howeAction (a, b) f) = b.conj (C.momentRight D f) := by
  rw [momentRight, C.bilAdjoint_howeAction D ha hb, howeAction_comp, momentRight]

theorem homB_howeAction (ha : a ∈ C.isometryGroup) (hb : b ∈ D.isometryGroup)
    (f k : V →ₗ[ℂ] W) :
    C.homB D (howeAction (a, b) f) (howeAction (a, b) k) = C.homB D f k := by
  rw [homB_apply, homB_apply, C.bilAdjoint_howeAction D ha hb, howeAction_comp,
    LinearMap.trace_conj']

theorem howeAction_mem_isometryGroup (hd : C.IsHoweDual D)
    (ha : a ∈ C.isometryGroup) (hb : b ∈ D.isometryGroup) :
    howeAction (a, b) ∈ (C.howeSpace D hd).isometryGroup :=
  C.homB_howeAction D ha hb

theorem howeAction_mem_realGroup (hd : C.IsHoweDual D)
    (ha : a ∈ C.realGroup) (hb : b ∈ D.realGroup) :
    howeAction (a, b) ∈ (C.howeSpace D hd).realGroup :=
  ⟨C.howeAction_mem_isometryGroup D hd ha.1 hb.1, C.homJ_howeAction D ha hb⟩

theorem howeAction_mem_complexK (hd : C.IsHoweDual D)
    (ha : a ∈ C.complexK) (hb : b ∈ D.complexK) :
    howeAction (a, b) ∈ (C.howeSpace D hd).complexK :=
  ⟨C.howeAction_mem_isometryGroup D hd ha.1 hb.1, C.homL_howeAction D ha hb⟩

theorem howeAction_mem_compactGroup (hd : C.IsHoweDual D)
    (ha : a ∈ C.compactGroup) (hb : b ∈ D.compactGroup) :
    howeAction (a, b) ∈ (C.howeSpace D hd).compactGroup :=
  ⟨C.howeAction_mem_realGroup D hd ha.1 hb.1, C.homL_howeAction D ⟨ha.1.1, ha.2⟩ ⟨hb.1.1, hb.2⟩⟩

end BMSZ.ClassicalSpace
