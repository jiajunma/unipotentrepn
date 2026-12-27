import CombUnipotent.Analysis.CartanLieBracket

/-! # Independent real positive root vectors and their Cartan images -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

abbrev Pos (R : Signature) := R.Positive → ℝ

structure Positive (H : Seed C R) where
  e : R.Positive → Module.End ℂ V
  mem : ∀ i, e i ∈ real C
  acts : ∀ i, Acts H (fun t ↦ R.rootVal t i) (e i)
  indep : LinearIndependent ℝ e

def noncompact (C : ClassicalSpace V) : Submodule ℝ (Module.End ℂ V) where
  carrier := {A | A ∈ real C ∧ C.theta A = -A}
  zero_mem' := ⟨(real C).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨(real C).add_mem hx hy,by rw [map_add,hx',hy',neg_add]⟩
  smul_mem' := by
    rintro c x ⟨hx,hx'⟩
    exact ⟨(real C).smul_mem c hx,by rw [LinearMap.map_smul_of_tower,hx',smul_neg]⟩

theorem theta_real (h : A ∈ real C) : C.theta A ∈ real C := by
  refine ⟨C.theta_mem_g h.1,(C.sigma_eq_iff _).mp ?_⟩
  rw [C.sigma_theta,(C.sigma_eq_iff _).mpr h.2]

namespace Positive
variable (P : Positive H)

def sum : Pos R →ₗ[ℝ] Module.End ℂ V where
  toFun x := ∑ i, x i • P.e i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul,Finset.smul_sum]

theorem sum_mem (x) : P.sum x ∈ real C :=
  (real C).sum_mem fun i _ ↦ (real C).smul_mem (x i) (P.mem i)

theorem sum_zero {x} (h : P.sum x = 0) : x = 0 :=
  funext ((Fintype.linearIndependent_iff.mp P.indep) x h)

def minus : Pos R →ₗ[ℝ] Module.End ℂ V :=
  P.sum - (C.theta.restrictScalars ℝ).comp P.sum

theorem minus_apply (x) : P.minus x = P.sum x - C.theta (P.sum x) := rfl

theorem minus_mem (x) : P.minus x ∈ noncompact C := by
  rw [minus_apply]
  exact ⟨(real C).sub_mem (P.sum_mem x) (theta_real (P.sum_mem x)),
    by rw [map_sub,C.theta_sq,neg_sub]⟩

theorem theta_acts (i) : Acts H (fun t ↦ -R.rootVal t i) (C.theta (P.e i)) :=
  (P.acts i).theta (fun t ↦ map_neg (R.rootLin i) t)

theorem sum_support (x) {t} (ht : t ∈ ordered R \ walls R) (i j)
    (h : entry H i j (P.sum x) ≠ 0) : exponent H t i < exponent H t j := by
  by_contra hn
  apply h
  change entry H i j (∑ a, x a • P.e a) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a _
  have he : entry H i j (P.e a) = 0 := by
    by_contra hz
    exact hn (by rw [acts_iff.mp (P.acts a) i j hz t]; exact lt_add_of_pos_left _ (root_pos R ht a))
  rw [LinearMap.map_smul_of_tower,he,smul_zero]

theorem theta_support (x) {t} (ht : t ∈ ordered R \ walls R) (i j)
    (h : entry H i j (C.theta (P.sum x)) ≠ 0) : exponent H t j < exponent H t i := by
  by_contra hn
  apply h
  change entry H i j (C.theta (∑ a, x a • P.e a)) = 0
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  have he : entry H i j (C.theta (P.e a)) = 0 := by
    by_contra hz
    apply hn
    rw [acts_iff.mp (P.theta_acts a) i j hz t]
    exact add_lt_of_neg_left _ (neg_neg_of_pos (root_pos R ht a))
  rw [LinearMap.map_smul_of_tower,LinearMap.map_smul_of_tower,he,smul_zero]

theorem independent (x : Pos R) (v) (h : P.minus x + gen H v = 0) :
    x = 0 ∧ v = 0 := by
  obtain ⟨t,ht⟩ := regular_nonempty R
  have he : P.sum x = 0 := by
    apply entry_ext (H := H)
    intro i j
    rw [map_zero]
    by_contra hz
    have hs := P.sum_support x ht i j hz
    have hn : entry H i j (C.theta (P.sum x)) = 0 :=
      Classical.byContradiction fun hc ↦ hs.not_ge (P.theta_support x ht i j hc).le
    have hn' : i ≠ j := fun he ↦ hs.ne (congrArg (exponent H t) he)
    have hh := congrArg (entry H i j) h
    simp [minus_apply,hn,entry_gen,hn'] at hh
    exact hz hh
  have hx := P.sum_zero he
  rw [hx,map_zero,zero_add] at h
  exact ⟨hx,gen_inj H (h.trans (map_zero _).symm)⟩

end Positive
end BMSZ.Analysis.Polar.Lie
