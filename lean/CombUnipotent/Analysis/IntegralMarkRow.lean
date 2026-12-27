import CombUnipotent.Analysis.IntegralMarkDet

/-! # Primitive row determinants on both eigenspaces -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


structure Central (C : ClassicalSpace V) (e : Module.End ℂ V) (g : V ≃ₗ[ℂ] V) : Prop where
  grade : ∀ x, C.S (g x) = g (C.S x)
  commute : ∀ x, e (g x) = g (e x)

def band (C : ClassicalSpace V) (e : Module.End ℂ V) (g : V ≃ₗ[ℂ] V) (n : ℕ) (a : ℂ) :=
  detOn g (C.kernelEnd e n a)

def row (C : ClassicalSpace V) (e : Module.End ℂ V) (g : V ≃ₗ[ℂ] V) (n : ℕ) (a : ℂ) :=
  band C e g n a / band C e g (n+1) a

def layer (C : ClassicalSpace V) (e : Module.End ℂ V) (n : ℕ) (a : ℂ) :=
  C.S.eigenspace a ⊓ range (e ^ n)

def gradeDet (C : ClassicalSpace V) (g : V ≃ₗ[ℂ] V) (a : ℂ) :=
  detOn g (C.S.eigenspace a)

def sheet (C : ClassicalSpace V) (e : Module.End ℂ V) (g : V ≃ₗ[ℂ] V) (n : ℕ) (a : ℂ) :=
  detOn g (layer C e n a)

omit [FiniteDimensional ℂ V] in
theorem sheet_zero (C : ClassicalSpace V) (e : Module.End ℂ V) (g : V ≃ₗ[ℂ] V) (a : ℂ) :
    sheet C e g 0 a = gradeDet C g a := by
  have h : range (1 : Module.End ℂ V) = ⊤ := range_eq_top.mpr (fun x ↦ ⟨x,rfl⟩)
  rw [sheet,layer,pow_zero,h,inf_top_eq,gradeDet]

namespace Central

variable (q : Central C e g)

omit [FiniteDimensional ℂ V] in
theorem of_conj (h : g ∈ C.complexK) (he : g.conj e = e) : Central C e g where
  grade := (C.mem_complexK.mp h).2
  commute x := by
    have hx := LinearMap.congr_fun he (g x)
    change g (e (g.symm (g x))) = _ at hx
    rwa [LinearEquiv.symm_apply_apply,eq_comm] at hx

include q

omit [FiniteDimensional ℂ V] in
theorem stable_grade (a : ℂ) : Stable g (C.S.eigenspace a) := by
  intro x hx
  rw [Module.End.mem_eigenspace_iff,q.grade,Module.End.mem_eigenspace_iff.mp hx,map_smul]

omit [FiniteDimensional ℂ V] in
theorem power (n : ℕ) (x : V) : (e ^ n) (g x) = g ((e ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,q.commute]

omit [FiniteDimensional ℂ V] in
theorem stable_layer (n : ℕ) (a : ℂ) : Stable g (layer C e n a) := by
  rintro x ⟨ha,v,rfl⟩
  exact ⟨q.stable_grade a _ ha,g v,q.power n v⟩

omit [FiniteDimensional ℂ V] in
theorem stable_end (n : ℕ) (a : ℂ) : Stable g (C.kernelEnd e n a) := by
  intro x hx
  obtain ⟨he,ha,v,rfl⟩ := (C.mem_kernelEnd _ _ _ _).mp hx
  rw [C.mem_kernelEnd,q.commute,q.grade,he,ha,map_zero,map_smul]
  exact ⟨rfl,rfl,g v,q.power n v⟩

theorem band_ne (n : ℕ) (a : ℂ) : band C e g n a ≠ 0 := (q.stable_end n a).ne

theorem row_ne (n : ℕ) (a : ℂ) : row C e g n a ≠ 0 :=
  div_ne_zero (q.band_ne n a) (q.band_ne (n+1) a)

theorem band_step (n : ℕ) (a : ℂ) :
    band C e g n a = row C e g n a * band C e g (n+1) a :=
  (div_mul_cancel₀ _ (q.band_ne (n+1) a)).symm

/-- The actual induced action on the multiplicity space of chains of length n+1. -/
def primitive (q : Central C e g) (n : ℕ) (a : ℂ) : Module.End ℂ (C.kernelEndPiece e n a) :=
  let A := (C.kernelEnd e (n + 1) a).comap (C.kernelEnd e n a).subtype
  A.mapQ A (q.stable_end n a).auto.toLinearMap (fun x hx ↦ q.stable_end (n+1) a x.val hx)

theorem det_primitive (n : ℕ) (a : ℂ) :
    LinearMap.det (q.primitive n a) = row C e g n a := by
  let A := (C.kernelEnd e (n + 1) a).comap (C.kernelEnd e n a).subtype
  have hu := detOn_exact (q.stable_end n a) (q.stable_end (n+1) a)
    (C.kernelEnd_succ_le e n a) A.mkQ A.mkQ_surjective
    (fun _ ↦ Submodule.Quotient.mk_eq_zero _) (q.primitive n a) (fun _ ↦ rfl)
  change band C e g n a = band C e g (n+1) a * _ at hu
  rw [row,hu,mul_comm,mul_div_cancel_right₀ _ (q.band_ne (n+1) a)]

end Central

end BMSZ.ClassicalSpace.PolarOrbit
