import CombUnipotent.Analysis.CartanTangentCoordinates

/-! # Compact logarithmic derivatives in a fixed real root frame -/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {K : Subgroup G}

/-- A real root frame with the split involution written in coordinates. -/
structure Frame (R : Signature) (m : ℕ) (K : Subgroup G) (B : Type*)
    [NormedRing B] [NormedAlgebra ℝ B] where
  ρ : G →* B
  continuous : Continuous ρ
  faithful : Function.Injective ρ
  Φ : Space R m →ₗ[ℝ] B
  inj : Function.Injective Φ
  span : ∀ g, ∃ w, Φ w = ρ g - ρ g⁻¹
  skew : ∀ k : K, ρ k - ρ (k:G)⁻¹ ∈ (compact R m).map Φ
  stable : ∀ (k : K) w, ∃ u, Φ u = ρ (k:G)⁻¹ * Φ w * ρ k

namespace Frame
variable (T : Frame R m K B)

def read : B →L[ℝ] Space R m :=
  LinearMap.toContinuousLinearMap (T.Φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.inj)).choose

theorem read_apply (v : Space R m) : T.read (T.Φ v) = v :=
  DFunLike.congr_fun (T.Φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.inj)).choose_spec v

theorem read_mem {x : B} (h : x ∈ (compact R m).map T.Φ) :
    T.read x ∈ compact R m ∧ T.Φ (T.read x) = x := by
  obtain ⟨w,hw,rfl⟩ := h
  rw [read_apply]
  exact ⟨hw,rfl⟩

def rep := T.ρ.comp K.subtype

variable {T}

structure Arc (T : Frame R m K B) (a : Angular R m →ₗ[ℝ] Space R m) where
  f : Angular R m → K
  cont : Continuous f
  zero : f 0 = 1
  smooth : ContDiff ℝ 1 (T.rep ∘ f)
  inv : Differentiable ℝ (fun x ↦ T.rep (f x)⁻¹)
  deriv : ∀ u, fderiv ℝ (T.rep ∘ f) 0 u = T.Φ (a u)

namespace Arc
variable {a : Angular R m →ₗ[ℝ] Space R m} (A : Arc T a)

def val := T.rep ∘ A.f

def derivL (x : Angular R m) (u : Angular R m) :=
  T.read (T.rep (A.f x)⁻¹ * fderiv ℝ A.val x u)

def derivR (x : Angular R m) (u : Angular R m) :=
  T.read (fderiv ℝ A.val x u * T.rep (A.f x)⁻¹)

theorem logL (x u : Angular R m) :
    A.derivL x u ∈ compact R m ∧ fderiv ℝ A.val x u = A.val x * T.Φ (A.derivL x u) := by
  obtain ⟨hc,he⟩ := T.read_mem (tangent_left T.rep ((compact R m).map T.Φ) T.skew
    (p := A.f) (A.smooth.differentiable one_ne_zero x) (A.inv x) u)
  refine ⟨hc,?_⟩
  unfold derivL val
  rw [he,Function.comp_apply,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

theorem logR (x u : Angular R m) :
    A.derivR x u ∈ compact R m ∧ fderiv ℝ A.val x u = T.Φ (A.derivR x u) * A.val x := by
  obtain ⟨hc,he⟩ := T.read_mem (tangent_right T.rep ((compact R m).map T.Φ) T.skew
    (p := A.f) (A.smooth.differentiable one_ne_zero x) (A.inv x) u)
  refine ⟨hc,?_⟩
  unfold derivR val
  rw [he,Function.comp_apply,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

theorem derivL_zero (u : Angular R m) : A.derivL 0 u = a u := by
  rw [derivL,val,A.deriv,A.zero,inv_one,map_one,one_mul,read_apply]

theorem derivR_zero (u : Angular R m) : A.derivR 0 u = a u := by
  rw [derivR,val,A.deriv,A.zero,inv_one,map_one,mul_one,read_apply]


theorem continuousL (u : Angular R m) : Continuous (fun x ↦ A.derivL x u) := by
  have h : Continuous (fun x ↦ T.rep (A.f x)⁻¹) := (A.inv.continuous)
  exact T.read.continuous.comp (h.mul ((A.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem continuousR (u : Angular R m) : Continuous (fun x ↦ A.derivR x u) := by
  have h : Continuous (fun x ↦ T.rep (A.f x)⁻¹) := (A.inv.continuous)
  exact T.read.continuous.comp (((A.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul h)

end Arc
end Frame
end BMSZ.Analysis.Polar.Tangent
