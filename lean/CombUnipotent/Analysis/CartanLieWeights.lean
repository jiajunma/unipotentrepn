import CombUnipotent.Analysis.CartanLieBasis

/-! # Weight spaces in the complex Lie algebra and the two involutions -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Real

def Acts (H : Seed C R) (χ : Coord R.rank → ℝ) (A : Module.End ℂ V) : Prop :=
  ∀ t, A * H.scale t = (exp (χ t) : ℂ) • (H.scale t * A)

def exponent (H : Seed C R) (t : Coord R.rank) (i : Fin (Module.finrank ℂ V)) :=
  Weights.axis t (H.spectrum.enum i)

def entry (H : Seed C R) (i j : Fin (Module.finrank ℂ V)) :
    Module.End ℂ V →ₗ[ℂ] ℂ :=
  (H.D.b.coord i).comp (LinearMap.applyₗ (H.D.b j))

theorem entry_apply (H : Seed C R) (A : Module.End ℂ V) (i j) :
    entry H i j A = H.D.b.coord i (A (H.D.b j)) := rfl

theorem entry_ext {H : Seed C R} {X Y : Module.End ℂ V}
    (h : ∀ i j, entry H i j X = entry H i j Y) : X = Y := by
  apply H.D.b.ext
  intro j
  exact H.D.b.repr.injective (Finsupp.ext (fun i ↦ h i j))

theorem coord_eigen (H : Seed C R) {f : Module.End ℂ V}
    {c : Fin (Module.finrank ℂ V) → ℂ} (h : ∀ i, f (H.D.b i) = c i • H.D.b i)
    (i) (x : V) : H.D.b.coord i (f x) = c i * H.D.b.coord i x := by
  have he : (H.D.b.coord i).comp f = c i • H.D.b.coord i := by
    apply H.D.b.ext
    intro j
    rw [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply]
    by_cases hij : i = j
    · rw [hij]
    · simp [Module.Basis.coord_apply,Module.Basis.repr_self,hij]
  exact DFunLike.congr_fun he x

theorem acts_iff :
    Acts H χ A ↔ ∀ i j, entry H i j A ≠ 0 → ∀ t,
      exponent H t j = χ t + exponent H t i := by
  have he (t i j) :
      entry H i j (A * H.scale t) =
        entry H i j ((exp (χ t) : ℂ) • (H.scale t * A)) ↔
      entry H i j A ≠ 0 → exponent H t j = χ t + exponent H t i := by
    rw [map_smul,entry_apply,entry_apply,mul_apply_eq_comp,mul_apply_eq_comp,H.scale_basis,
      map_smul,map_smul,coord_eigen H (H.scale_basis t),smul_eq_mul,smul_eq_mul,
      ← mul_assoc,← Complex.ofReal_mul]
    unfold Seed.weight exponent
    rw [← Real.exp_add]
    by_cases hz : entry H i j A = 0
    · rw [← entry_apply,hz]
      simp
    · rw [← entry_apply,mul_left_inj' hz,Complex.ofReal_inj,Real.exp_injective.eq_iff]
      simp [hz]
  constructor
  · intro h i j hn t
    exact (he t i j).mp (congrArg _ (h t)) hn
  · intro h t
    exact entry_ext (H := H) (fun i j ↦ (he t i j).mpr (fun hn ↦ h i j hn t))

theorem Acts.smul (h : Acts H χ A) (c : ℂ) : Acts H χ (c • A) := by
  intro t
  rw [smul_mul_assoc,h,mul_smul_comm,smul_comm]

theorem Acts.add {D : Module.End ℂ V} (h : Acts H χ A) (h' : Acts H χ D) :
    Acts H χ (A + D) := by
  intro t
  rw [add_mul,h,h',mul_add,smul_add]

theorem Acts.sigma (h : Acts H χ A) : Acts H χ (C.sigma A) := by
  intro t
  ext x
  obtain ⟨y,rfl⟩ := C.J_surjective x
  rw [mul_apply_eq_comp,← H.scale_real,C.sigma_J,LinearMap.smul_apply,mul_apply_eq_comp,
    C.sigma_J,← H.scale_real]
  have he := DFunLike.congr_fun (h t) y
  rw [mul_apply_eq_comp,LinearMap.smul_apply,mul_apply_eq_comp] at he
  rw [he,map_smulₛₗ,Complex.conj_ofReal]

theorem scale_L (H : Seed C R) (t) (x) : H.scale t (C.L x) = C.L (H.scale (-t) x) := by
  have h := (mul_inv_eq_iff_eq_mul.mp (H.axis_inv (-t))).symm
  have he := congrArg (fun g : C.realGroup ↦ g.val x) h
  change H.scale (- -t) (C.L x) = C.L (H.scale (-t) x) at he
  rwa [neg_neg] at he

theorem Acts.theta (h : Acts H χ A) (hχ : ∀ t, χ (-t) = -χ t) :
    Acts H (-χ) (C.theta A) := by
  intro t
  ext x
  obtain ⟨y,rfl⟩ : ∃ y, C.L y = x :=
    ⟨C.d • C.L x,by rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]⟩
  rw [mul_apply_eq_comp,scale_L,C.theta_L,LinearMap.smul_apply,mul_apply_eq_comp,
    C.theta_L,scale_L]
  have he := DFunLike.congr_fun (h (-t)) y
  rw [mul_apply_eq_comp,LinearMap.smul_apply,mul_apply_eq_comp,hχ] at he
  rw [he,map_smul]
  rfl

end BMSZ.Analysis.Polar.Lie
