import CombUnipotent.Analysis.IntegralGradedGood

/-! # Homogeneous classes in a good filtration -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module

variable {V X : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] (F : Layers V X)

instance scalarTower : IsScalarTower ℂ (Poly V) F.Gr where
  smul_assoc c p x := by
    rw [Algebra.smul_def,mul_smul]
    change MvPolynomial.C c • (p • x) = _
    rw [F.smul_eq,Symbol.scalar]
    rfl

def pureSection (n : ℕ) : F.space n →ₗ[ℂ] F.sections where
  toFun x := ⟨fun m ↦ if m = n then x.val else 0,by
    refine ⟨fun m ↦ ?_,n+1,fun m hm ↦ ite_eq_right (by omega)⟩
    dsimp only
    split
    · subst m
      exact x.prop
    exact (F.space m).zero_mem⟩
  map_add' x y := by
    apply Subtype.ext
    funext m
    by_cases h : m = n <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    funext m
    by_cases h : m = n <;> simp [h]

def term (n : ℕ) : F.space n →ₗ[ℂ] F.Gr := F.lower.mkQ.comp (F.pureSection n)

theorem term_zero (n : ℕ) (x : F.space (n+1)) (h : x.val ∈ F.space n) :
    F.term (n+1) x = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro m
  change (if m+1 = n+1 then x.val else 0) ∈ F.space m
  split
  · have : m = n := by omega
    subst m
    exact h
  exact (F.space m).zero_mem

theorem term_act (n : ℕ) (x : F.space n) (a : Coordinate V) :
    F.term (n+1) ⟨F.act a x.val,F.step a n _ x.prop⟩ =
      MvPolynomial.X (R := ℂ) a • F.term n x := by
  rw [F.X_smul,term,term,LinearMap.comp_apply,LinearMap.comp_apply,F.symbol_mk]
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext m
  cases m with
  | zero => simp [pureSection,shift]
  | succ m => by_cases h : m = n <;> simp [pureSection,shift,move,h]

theorem expand (z : F.sections) (N : ℕ) (h : ∀ n ≥ N, z.val n = 0) :
    F.lower.mkQ z = ∑ n ∈ Finset.range N, F.term n ⟨z.val n,z.prop.1 n⟩ := by
  simp only [term,LinearMap.comp_apply,← map_sum]
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext m
  rw [Submodule.coe_sum,Finset.sum_apply]
  simp [pureSection,Finset.sum_ite_eq,Finset.mem_range]
  exact h m

end BMSZ.Analysis.SectionTen.Moment.Layers
