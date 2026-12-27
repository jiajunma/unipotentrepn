import CombUnipotent.Analysis.CartanLieSlots

/-! # Explicit complex positive root vectors from the defining bilinear form -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open LinearMap.BilinForm

variable (H : Seed C R)

def vec (i : Slots R) := H.D.b (H.spectrum.enum.symm i)

def read (i : Slots R) := H.D.b.coord (H.spectrum.enum.symm i)

theorem read_vec (i j : Slots R) : read H i (vec H j) = if i = j then 1 else 0 := by
  simp [read,vec,Module.Basis.coord_apply,Finsupp.single_apply]

theorem read_scale (i : Slots R) (x : V) (t : Coord R.rank) :
    read H i (H.scale t x) = (Real.exp (Weights.axis t i) : ℂ) * read H i x := by
  rw [read,coord_eigen H (H.scale_basis t),Seed.weight,H.spectrum.enum.apply_symm_apply]

variable [FiniteDimensional ℂ V]

def dual (i : Slots R) := (C.B.toDual C.nondegenerate).symm (read H i)

theorem dual_pair (i : Slots R) (x : V) : C.B (dual H i) x = read H i x :=
  DFunLike.congr_fun ((C.B.toDual C.nondegenerate).apply_symm_apply (read H i)) x

def raw (a : R.Positive) : Module.End ℂ V :=
  (read H (slots R a).1).smulRight (dual H (slots R a).2) -
    C.ε • (read H (slots R a).2).smulRight (dual H (slots R a).1)

theorem raw_pair (a : R.Positive) (x y : V) :
    C.B (raw H a x) y =
      read H (slots R a).1 x * read H (slots R a).2 y -
      C.ε * (read H (slots R a).2 x * read H (slots R a).1 y) := by
  simp only [raw,LinearMap.sub_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    sub_left,smul_left,dual_pair]

theorem raw_mem (a : R.Positive) : raw H a ∈ C.g := by
  intro x y
  rw [C.B_swap (raw H a y),raw_pair,raw_pair]
  generalize read H (slots R a).1 x = p
  generalize read H (slots R a).2 x = q
  generalize read H (slots R a).1 y = r
  generalize read H (slots R a).2 y = s
  linear_combination -p * s * C.ε_sq

theorem raw_acts (a : R.Positive) : Acts H (fun t ↦ R.rootVal t a) (raw H a) := by
  intro t
  ext x
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro z
  obtain ⟨y,hy⟩ := (H.axis t).val.surjective z
  change H.scale t y = z at hy
  rw [← hy,sub_left,mul_apply_eq_comp,LinearMap.smul_apply,mul_apply_eq_comp,smul_left,
    H.scale_isometry,raw_pair,raw_pair]
  dsimp only
  rw [← slots_weight,Real.exp_add,Complex.ofReal_mul]
  simp only [read_scale]
  ring

theorem raw_other {a b : R.Positive} (h : a ≠ b) :
    C.B (raw H a (vec H (slots R b).1)) (vec H (slots R b).2) = 0 := by
  rw [raw_pair,read_vec,read_vec,read_vec,read_vec]
  have h₁ : (slots R a).1 ≠ (slots R b).1 ∨ (slots R a).2 ≠ (slots R b).2 := by
    by_contra! he
    exact h (slots_inj R (Prod.ext he.1 he.2))
  have h₂ : (slots R a).1 ≠ (slots R b).2 ∨ (slots R a).2 ≠ (slots R b).1 := by
    by_contra! he
    exact h (slots_swap R a b (Prod.ext he.1 he.2))
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> simp [h₁,h₂]

theorem raw_self (hC : Matched C R) (a : R.Positive) :
    C.B (raw H a (vec H (slots R a).1)) (vec H (slots R a).2) ≠ 0 := by
  rw [raw_pair,read_vec,read_vec,read_vec,read_vec]
  by_cases h : (slots R a).1 = (slots R a).2
  · norm_num [h,hC.eps,sign,slots_diag R a h]
  · simp [h,Ne.symm h]

theorem raw_independent (hC : Matched C R) : LinearIndependent ℂ (raw H) := by
  refine Fintype.linearIndependent_iff.mpr fun f hf i ↦ ?_
  let x := vec H (slots R i).1
  let y := vec H (slots R i).2
  have he := congrArg (fun A : Module.End ℂ V ↦ C.B (A x) y) hf
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,LinearMap.zero_apply,map_zero,
    LinearMap.sum_apply,map_smul,smul_eq_mul] at he
  rw [Finset.sum_eq_single i] at he
  · exact (mul_eq_zero.mp he).resolve_right (raw_self H hC i)
  · intro j _ hj
    exact mul_eq_zero_of_right _ (raw_other H hj)
  · simp

end BMSZ.Analysis.Polar.Lie
