import CombUnipotent.Theory.GoodIntegralOscillatorCWHeckeCriterion

/-!
# A nonzero trace on a cyclic finite matrix block

The space spanned by the compressed tests is closed under products.
It need not contain an identity. Stabilizing the ranges of two-sided
multiplication yields an idempotent fixing any specified cyclic vector.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
open Module Filter
open scoped Classical

theorem partial_identity {D : Type} [Ring D] [Algebra ℂ D] [FiniteDimensional ℂ D]
    (M : Submodule ℂ D) (hm : ∀ a ∈ M, ∀ b ∈ M, a*b ∈ M) (a : D) (ha : a ∈ M) :
    ∃ n : ℕ, ∃ e ∈ M, IsIdempotentElem e ∧ e * a^(2*n+1) = a^(2*n+1) := by
  let f : Module.End ℂ M :=
    { toFun := fun b ↦ ⟨a*b.val*a,hm _ (hm _ ha _ b.prop) _ ha⟩
      map_add' := fun b c ↦ Subtype.ext (by
        change a * (b.val+c.val) * a = a*b.val*a + a*c.val*a
        rw [mul_add,add_mul])
      map_smul' := fun z b ↦ Subtype.ext (by
        change a * (z • b.val) * a = z • (a*b.val*a)
        rw [mul_smul_comm,smul_mul_assoc]) }
  have hp (n : ℕ) (b : M) : ((f^n) b).val = a^n*b.val*a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      change a*((f^n) b).val*a = _
      rw [ih]
      calc
        _ = (a*a^n)*b.val*(a^n*a) := by simp only [mul_assoc]
        _ = _ := by rw [← pow_succ',← pow_succ]
  obtain ⟨n,hn⟩ := (LinearMap.eventually_iInf_range_pow_eq f).exists
  have h : (f^n) ⟨a,ha⟩ ∈ LinearMap.range (f^(2*n+1)) :=
    (hn ▸ iInf_le (fun k ↦ LinearMap.range (f^k)) (2*n+1) :
      LinearMap.range (f^n) ≤ _) ⟨_,rfl⟩
  obtain ⟨b,hb⟩ := h
  have e := congrArg Subtype.val hb
  rw [hp,hp] at e
  have hd : ((f^n) ⟨a,ha⟩).val = a^(2*n+1) := by
    rw [hp]
    change a^n*a*a^n = _
    rw [← pow_succ,← pow_add,show n+1+n = 2*n+1 by omega]
  have he : a^(2*n+1)*b.val*a^(2*n+1) = a^(2*n+1) := e.trans ((hp _ _).symm.trans hd)
  have hm' : a^(2*n+1) ∈ M := hd ▸ ((f^n) ⟨a,ha⟩).prop
  refine ⟨n,_,hm _ hm' _ b.prop,?_,he⟩
  unfold IsIdempotentElem
  rw [← mul_assoc,he]

variable {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

theorem trace_witness (M : Submodule ℂ (Blocks V)) (h : Cyclic M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a*b ∈ M) (j : ι) (x : V j) (hx : x ≠ 0) :
    ∃ e ∈ M, LinearMap.trace ℂ (V j) (e j) ≠ 0 := by
  obtain ⟨a,ha,he⟩ := h j x hx x
  obtain ⟨n,b,hb,hp,hd⟩ := partial_identity M hm a ha
  have hf (m : ℕ) : (a^m) j x = x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',Pi.mul_apply,mul_apply_eq_comp,ih,he]
  have hi : IsIdempotentElem (b j) := congrFun hp j
  refine ⟨b,hb,?_⟩
  intro ht
  have hz := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hi).mp ht
  have hh := DFunLike.congr_fun (congrFun hd j) x
  rw [Pi.mul_apply,mul_apply_eq_comp,hf,hz,LinearMap.zero_apply] at hh
  exact hx hh.symm

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images.MatrixFamily
