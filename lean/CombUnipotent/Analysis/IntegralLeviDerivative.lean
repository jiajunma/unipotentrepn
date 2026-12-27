import CombUnipotent.Analysis.IntegralLeviReading

/-! # The first derivatives of the determinant factors at the identity -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit
open scoped Classical Topology
open Filter

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {x p : Module.End ℂ V}
  {u v : ℂ → ℂ} {a b : ℂ} {ι : Type*}


structure UnitDerivative (u : ℂ → ℂ) (a : ℂ) : Prop where
  unit : u 0 = 1
  derivative : HasDerivAt u a 0

namespace UnitDerivative

theorem constant : UnitDerivative (fun _ ↦ 1) 0 :=
  ⟨rfl,hasDerivAt_const _ _⟩

theorem mul (hu : UnitDerivative u a) (hv : UnitDerivative v b) :
    UnitDerivative (fun z ↦ u z * v z) (a+b) :=
  ⟨by rw [hu.unit,hv.unit,one_mul],by
    simpa only [hu.unit,hv.unit,mul_one,one_mul] using hu.derivative.fun_mul hv.derivative⟩

theorem div (hu : UnitDerivative u a) (hv : UnitDerivative v b) :
    UnitDerivative (fun z ↦ u z / v z) (a-b) :=
  ⟨by rw [hu.unit,hv.unit,div_one],by
    simpa only [hu.unit,hv.unit,mul_one,one_mul,one_pow,div_one] using
      hu.derivative.fun_div hv.derivative (by rw [hv.unit];exact one_ne_zero)⟩

theorem inverse (hu : UnitDerivative u a) : UnitDerivative (fun z ↦ (u z)⁻¹) (-a) := by
  simpa only [zero_sub,one_div] using constant.div hu

theorem pow (hu : UnitDerivative u a) (n : ℕ) :
    UnitDerivative (fun z ↦ u z ^ n) ((n:ℂ)*a) :=
  ⟨by rw [hu.unit,one_pow],by
    simpa only [hu.unit,one_pow,mul_one] using hu.derivative.fun_pow n⟩

theorem intPow (hu : UnitDerivative u a) (n : ℤ) :
    UnitDerivative (fun z ↦ u z ^ n) ((n:ℂ)*a) := by
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast] using hu.pow m
  | negSucc m =>
    rw [show Int.negSucc m = -((m+1:ℕ):ℤ) by omega]
    simpa only [zpow_neg,zpow_natCast,Int.cast_neg,Int.cast_natCast,neg_mul]
      using (hu.pow (m+1)).inverse

theorem prod {f : ι → ℂ → ℂ} {d : ι → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, UnitDerivative (f i) (d i)) :
    UnitDerivative (fun z ↦ ∏ i ∈ s, f i z) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp [constant]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem congr (hu : UnitDerivative u a) (he : u =ᶠ[𝓝 0] v) : UnitDerivative v a :=
  ⟨he.eq_of_nhds.symm.trans hu.unit,hu.derivative.congr_of_eventuallyEq he.symm⟩
end UnitDerivative

theorem deriv_exists {f : ι → ℂ → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) 0) :
    DifferentiableAt ℂ (fun z ↦ ∏ i ∈ s, f i z) 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).fun_mul
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem deriv_zero {f : ι → ℂ → ℂ} (s : Finset ι)
    (h : ∀ i, DifferentiableAt ℂ (f i) 0) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j)
    (h₁ : f i 0 = 0) (h₂ : f j 0 = 0) :
    HasDerivAt (fun z ↦ ∏ i ∈ s, f i z) (0:ℂ) 0 := by
  have h₀ : HasDerivAt (fun z ↦ f i z * f j z) (0:ℂ) 0 := by
    simpa only [h₁,h₂,mul_zero,zero_mul,zero_add] using
      (h i).hasDerivAt.fun_mul (h j).hasDerivAt
  have hs := deriv_exists (f := f) ((s.erase i).erase j) (fun k _ ↦ h k)
  have he : (fun z ↦ ∏ i ∈ s, f i z) = fun z ↦
      (f i z * f j z) * ∏ k ∈ (s.erase i).erase j, f k z := by
    funext z
    rw [← Finset.mul_prod_erase _ _ hi,← Finset.mul_prod_erase _ _
      (Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩),mul_assoc]
  rw [he]
  simpa only [h₁,zero_mul,zero_add] using h₀.fun_mul hs.hasDerivAt

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
