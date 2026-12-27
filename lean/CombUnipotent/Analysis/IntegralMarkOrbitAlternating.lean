import CombUnipotent.Orbit.SignedExistence
import CombUnipotent.Analysis.IntegralMarkOrbitQuaternionic

/-! # Signs of diagonal string gradings -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

variable {l : ℕ} (A : StringFamily C l)

variable {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]

def sumGrade (x : ∀ i, Module.End ℂ (M i)) (a : ℂ) :
    (sumMap x).eigenspace a ≃ₗ[ℂ] (∀ i, (x i).eigenspace a) where
  toFun v i := ⟨v.val i,Module.End.mem_eigenspace_iff.mpr
    (congrFun (Module.End.mem_eigenspace_iff.mp v.prop) i)⟩
  invFun z := ⟨fun i ↦ (z i).val,Module.End.mem_eigenspace_iff.mpr
    (funext fun i ↦ Module.End.mem_eigenspace_iff.mp (z i).prop)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem size_sum [∀ i, FiniteDimensional ℂ (M i)] (x : ∀ i, Module.End ℂ (M i)) :
    size (sumMap x) = ∑ i, size (x i) := by
  rw [size,(sumGrade x 1).finrank_eq,(sumGrade x (-1)).finrank_eq,
    finrank_pi_fintype,finrank_pi_fintype]
  apply Prod.ext <;> simp [size,Prod.fst_sum,Prod.snd_sum]

omit [FiniteDimensional ℂ V] in
theorem size_neg (x : Module.End ℂ V) : size (-x) = (size x).swap := by
  have h (a : ℂ) : (-x).eigenspace a = x.eigenspace (-a) := by
    ext
    rw [Module.End.mem_eigenspace_iff,Module.End.mem_eigenspace_iff,LinearMap.neg_apply,
      neg_smul,neg_eq_iff_eq_neg]
  rw [size,h,h,neg_neg]
  rfl

def alt (s : Signs) : ℕ → Signs
  | 0 => s
  | n+1 => (alt s n).swap

omit [FiniteDimensional ℂ V] in
theorem size_sign (x : Module.End ℂ V) (n : ℕ) :
    size (((-1:ℂ)^n) • x) = alt (size x) n := by
  induction n with
  | zero => rw [pow_zero,one_smul,alt]
  | succ n ih => rw [pow_succ,mul_neg_one,neg_smul,size_neg,ih,alt]

theorem sum_swap (x : ι → Signs) :
    (∑ i, x i).swap = ∑ i, (x i).swap := by
  apply Prod.ext <;> simp [Prod.fst_sum,Prod.snd_sum]

theorem signature_sum (s : Fin l → Signs) :
    fc (List.ofFn s) = ∑ i, alt (s i) i.val ∧
    sig (List.ofFn s) = ∑ i, ∑ j : Fin (i.val+1), alt (s i) j.val := by
  induction l with
  | zero => simp [fc,sig]
  | succ l ih =>
    obtain ⟨hf,hs⟩ := ih (fun i ↦ s i.succ)
    constructor
    · rw [List.ofFn_succ,Fin.sum_univ_succ]
      change s 0 + (fc (List.ofFn fun i ↦ s i.succ)).swap = _
      rw [hf,sum_swap]
      rfl
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    change s 0 + sig (List.ofFn fun i ↦ s i.succ) + (fc (List.ofFn fun i ↦ s i.succ)).swap = _
    rw [hs,hf,sum_swap,add_assoc,← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (Fin.sum_univ_castSucc
      (fun j : Fin (i.val+1+1) ↦ alt (s i.succ) j.val)).symm

end BMSZ.ClassicalSpace.PolarOrbit.Graded
