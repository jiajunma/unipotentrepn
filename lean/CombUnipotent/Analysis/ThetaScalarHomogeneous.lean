import CombUnipotent.Analysis.IntegralFockNull
import CombUnipotent.Analysis.ThetaScalarPowers
import CombUnipotent.Howe.CreationSpan

/-!
# Restricting homogeneous invariants to a linear summand

The algebraic polynomial coordinates of the oscillator can be compared
with powers of the dual on the full complexified Howe space. Only a
linear retraction onto the polarized summand is used.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open Module Moment.Fock BMSZ.Howe MvPolynomial

variable {ι E : Type*} [AddCommGroup E] [Module ℂ E]

theorem homogeneous_mul (i j : ℕ) :
    homogeneous E i * homogeneous E j ≤ homogeneous E (i+j) := by
  refine Submodule.mul_le.mpr ?_
  intro f hf g hg
  induction hf using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨L,rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem _ hg =>
      obtain ⟨M,rfl⟩ := hg
      refine Fischer.extract_product (⇑L) (⇑M) (i := i) (j := j) fun t ↦ ?_
      refine Submodule.subset_span ⟨t • L + M,?_⟩
      rfl
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem homogeneous_pow (d : ℕ) : (homogeneous E 1)^d ≤ homogeneous E d := by
  induction d with
  | zero =>
    rw [pow_zero,Submodule.one_le]
    exact Submodule.subset_span ⟨0,funext fun _ ↦ pow_zero _⟩
  | succ d ih =>
    rw [pow_succ]
    exact (mul_le_mul_left ih _).trans (homogeneous_mul _ _)

/-- Evaluate a polynomial after a change of variables. -/
def evaluate {V : Type*} (a : V → ι → ℂ) : Pol ι →ₐ[ℂ] (V → ℂ) where
  toFun p v := eval (a v) p
  map_one' := funext fun _ ↦ map_one _
  map_zero' := funext fun _ ↦ map_zero _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  commutes' c := by ext; simp [MvPolynomial.algebraMap_eq]

def restrict {V : Type*} (b : V → E) : (E → ℂ) →ₐ[ℂ] (V → ℂ) where
  toFun f v := f (b v)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem evaluate_mem (a : E →ₗ[ℂ] (ι → ℂ)) (d : ℕ) :
    (Slot ι d).map (evaluate a).toLinearMap ≤ homogeneous E d := by
  have h : (Slot ι 1).map (evaluate a).toLinearMap ≤ homogeneous E 1 := by
    rw [Slot,homogeneousSubmodule_one_eq_span_X,Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    refine Submodule.subset_span ⟨(LinearMap.proj i).comp a,?_⟩
    funext v
    change (a v i)^1 = eval (a v) (X i)
    rw [pow_one,eval_X]
  rw [Slot,← homogeneousSubmodule_one_pow,Submodule.map_pow]
  exact (pow_le_pow_left h _).trans (homogeneous_pow d)


variable {J : Type*} {a : E →ₗ[ℂ] (ι → ℂ)} {b : (ι → ℂ) →ₗ[ℂ] E}
  {G : Set (End ℂ E)} {q : J → Pol ι}

/-- It suffices to identify quadratic symbols on the summand. We do not
require any moment map identity away from that summand. -/
theorem restrict_invariants (hab : ∀ z, a (b z) = z)
    (hG : QuadraticInvariants G)
    (hs : ∀ f ∈ invariant G 2, ∃ w ∈ symbols q, ∀ z, eval z w = f (b z))
    {d : ℕ} (p : Slot ι d) (hp : ∀ g ∈ G, ∀ v, eval (a (g v)) p.val = eval (a v) p.val) :
    p.val = 0 ∨ ∃ n : ℕ, d = 2*n ∧ p.val ∈ (symbols q)^n := by
  have h : evaluate a p.val ∈ invariant G d :=
    ⟨evaluate_mem a d ⟨p.val,p.prop,rfl⟩,hp⟩
  rcases Nat.even_or_odd d with he | ho
  · right
    obtain ⟨n,e⟩ := he
    have e' : d = 2*n := e.trans (two_mul n).symm
    refine ⟨n,e',?_⟩
    rw [show invariant G d = _ from (congrArg (invariant G) e').trans (hG.1 n)] at h
    let r := restrict b
    let u := evaluate (id : (ι → ℂ) → (ι → ℂ))
    have hq : (invariant G 2).map r.toLinearMap ≤ (symbols q).map u.toLinearMap := by
      rintro _ ⟨f,hf,rfl⟩
      obtain ⟨w,hw,e⟩ := hs f hf
      exact ⟨w,hw,funext e⟩
    have hh := pow_le_pow_left hq n
    rw [← Submodule.map_pow,← Submodule.map_pow] at hh
    obtain ⟨w,hw,e⟩ := hh (show r (evaluate a p.val) ∈ _ from ⟨_,h,rfl⟩)
    have hw' : w = p.val := by
      apply MvPolynomial.funext
      intro z
      change eval z w = eval z p.val
      exact (congrFun e z).trans (congrArg (fun t ↦ eval t p.val) (hab z))
    exact hw' ▸ hw
  left
  rw [hG.2 _ ho,Submodule.mem_bot] at h
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  exact (congrArg (fun t ↦ eval t p.val) (hab z).symm).trans (congrFun h (b z))

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
