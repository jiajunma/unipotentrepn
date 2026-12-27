import CombUnipotent.Analysis.IntegralLeviRational

/-! # First variation of finite-dimensional operators without choosing a norm -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


variable {p q : ℂ → Module.End ℂ V} {P Q : Module.End ℂ V}

def Variation (p : ℂ → Module.End ℂ V) (P : Module.End ℂ V) :=
  ∀ x : V, ∀ φ : Module.Dual ℂ V, HasDerivAt (fun z ↦ φ (p z x)) (φ (P x)) 0

theorem RationalEnd.variation (h : RationalEnd Ω p) (ha : Ω ∈ 𝓝 0) : ∃ P, Variation p P := by
  let e := Module.finBasis ℂ (Module.End ℂ V)
  let c i := deriv (fun z ↦ e.coord i (p z)) 0
  refine ⟨∑ i, c i • e i, fun v φ ↦ ?_⟩
  have he (z) : φ (p z v) = ∑ i, e.coord i (p z) * φ (e i v) := by
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,map_smul,map_sum,
      smul_eq_mul,Module.Basis.coord_apply] using
      (congrArg (fun w : Module.End ℂ V ↦ φ (w v)) (e.sum_repr (p z))).symm
  simp only [he,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ ↦ ((h.coord (e.coord i)).differentiable ha).hasDerivAt.mul_const _

namespace Variation

omit [FiniteDimensional ℂ V] in
theorem const (P : Module.End ℂ V) : Variation (fun _ ↦ P) 0 := by
  intro v φ
  simp only [LinearMap.zero_apply,map_zero]
  exact hasDerivAt_const _ _

theorem unique (h : Variation p P) (k : Variation p Q) : P = Q := by
  ext v
  apply (Module.finBasis ℂ V).ext_elem
  intro i
  exact (h v ((Module.finBasis ℂ V).coord i)).unique (k v _)

theorem product (h : Variation p P) (k : Variation q Q) :
    Variation (fun z ↦ p z * q z) (P * q 0 + p 0 * Q) := by
  intro v φ
  let e := Module.finBasis ℂ V
  have he (L N : Module.End ℂ V) : φ ((L * N) v) =
      ∑ i, e.coord i (N v) * φ (L (e i)) := by
    simpa only [Module.Basis.coord_apply,map_sum,map_smul,smul_eq_mul,mul_apply_eq_comp]
      using (congrArg (fun w ↦ φ (L w)) (e.sum_repr (N v))).symm
  rw [LinearMap.add_apply,map_add,add_comm]
  simp only [he,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (k v (e.coord i)).fun_mul (h (e i) φ)

theorem inverse (h : Variation p P) (h₀ : p 0 = 1) (he : ∀ z, p z * q z = 1)
    (k : Variation q Q) : Q = -P := by
  have h₁ := he 0
  rw [h₀,one_mul] at h₁
  have hr := h.product k
  simp only [h₀,h₁,mul_one,one_mul,he] at hr
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hr.unique (const 1))

theorem square (h : Variation p P) (h₀ : p 0 = 1) :
    Variation (fun z ↦ p z ^ 2) (P + P) := by
  simpa only [h₀,pow_two,mul_one,one_mul] using h.product h

end Variation

end BMSZ.Analysis.SectionTen.Moment.Cycle
