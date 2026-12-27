import CombUnipotent.Analysis.PrincipalWittSpace

/-! # Paired singular vectors and quaternionic nullity -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Datum
open Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Datum X)

theorem compact_J (k : A.K) (x : X) : k.val (A.J x) = A.J (k.val x) := by
  apply A.separate
  intro v
  obtain ⟨y,rfl⟩ := A.surjective k.val v
  rw [A.symm,A.symm (A.J (k.val x)),(A.mem_K k.val).mp k.property,A.skew]

theorem singular_J (g : A.G) (x : X) (r : ℝ)
    (h : ∀ y, A.dot (g x) (g y) = (exp r)^2 * A.dot x y) :
    g (A.J x) = exp (-2*r) • A.J (g x) := by
  have he : exp (-2*r) * (exp r)^2 = 1 := by
    rw [pow_two,← exp_add,← exp_add]
    ring_nf
    rw [exp_zero]
  have e : A.J (g (A.J x)) = -(exp (-2*r) • g x) := by
    apply A.separate
    intro v
    obtain ⟨y,rfl⟩ := A.surjective g v
    rw [A.symm,A.skew,A.sq,map_neg,A.symm y x,map_neg,LinearMap.neg_apply,map_smul,
      LinearMap.smul_apply,smul_eq_mul,h,← mul_assoc,he,one_mul]
  have hh := congrArg A.J e
  rw [A.sq,map_neg,map_smul,neg_inj] at hh
  exact hh

theorem singular_null (g : A.G) (x : X) (r : ℝ) (hr : 0 < r)
    (h : ∀ y, A.dot (g x) (g y) = (exp r)^2 * A.dot x y)
    (hR : ∀ q y, A.J (A.R q y) = A.R q (A.J y)) :
    ∀ q, A.dot x (A.R q (A.J x)) = 0 := by
  intro q
  have he := A.skew g x (A.R q x)
  rw [A.comm,hR,hR] at he
  have hz := h (A.R q (A.J x))
  rw [A.comm,A.singular_J g x r h,map_smul,map_smul,smul_eq_mul,he] at hz
  have hn : exp (-2*r) ≠ (exp r)^2 := by
    rw [pow_two,← exp_add]
    exact (exp_lt_exp.mpr (by linarith)).ne
  exact (mul_eq_mul_right_iff.mp hz).resolve_left hn

end BMSZ.Analysis.Principal.Model.Witt.Datum
