import CombUnipotent.Annihilator.PowerSpan

/-! # Recovering homogeneous directions from the regular dominant cone -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots}

theorem positive_integer {δ : B.Weight} (hr : R.RegularWeight δ)
    (hd : R.DominantWeight δ) (hi : δ ∈ R.weightGroup) (a : R.positive) :
    (1 : ℝ) ≤ (δ (R.coroot a.val)).re := by
  obtain ⟨n,e⟩ := hi a.val a.prop
  cases n with
  | negSucc n => exact (hd _ a.prop n (by simpa using e)).elim
  | ofNat n =>
    have he : δ (R.coroot a.val) = (n : ℂ) := by simpa using e
    have hn : n ≠ 0 := by intro h; exact hr _ a.prop (by simp [he,h])
    rw [he,Complex.natCast_re]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn

theorem along {δ : B.Weight} (hr : R.RegularWeight δ)
    (hd : R.DominantWeight δ) (hi : δ ∈ R.weightGroup) (ν : B.Weight) :
    ∃ N : ℕ, R.RegularWeight (ν+N • δ) ∧ R.DominantWeight (ν+N • δ) := by
  choose m hm using fun a : R.positive ↦ exists_nat_gt (-(ν (R.coroot a.val)).re)
  let N := Finset.univ.sup m
  refine ⟨N,(R.strictly_dominant _).mpr ?_⟩
  intro α hα k he
  let a : R.positive := ⟨α,hα⟩
  have le : m a ≤ N := Finset.le_sup (f := m) (Finset.mem_univ _)
  have hN : -(ν (R.coroot α)).re < (N : ℝ) := (hm a).trans_le (by exact_mod_cast le)
  have hδ : (1 : ℝ) ≤ (δ (R.coroot α)).re := positive_integer hr hd hi a
  have eq := congrArg Complex.re he
  rw [LinearMap.add_apply,LinearMap.smul_apply,nsmul_eq_mul,Complex.add_re,
    Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,Complex.neg_re,
    Complex.natCast_re] at eq
  nlinarith [show (0:ℝ) ≤ N from by positivity,show (0:ℝ) ≤ k from by positivity]

namespace Lattice
variable (Q : R.Lattice) (lam : B.Weight)

/-- We need only the span of the homogeneous vectors, never density
in the entire weight space when the lattice omits the centre. -/
def samples (d : ℕ) : Submodule ℂ (B.h → ℂ) :=
  Submodule.span ℂ {f | ∃ q : Q.Q, R.RegularWeight (lam+q.val) ∧
    R.DominantWeight (lam+q.val) ∧ (⇑(lam+q.val) : B.h → ℂ)^d = f}

theorem powers (h : RootGeometry R) (d : ℕ) :
    Powers.space (Submodule.span ℂ (Q.Q : Set B.Weight)) d ≤ Q.samples lam d := by
  obtain ⟨γ,hr,hd⟩ := Q.regular 0 h
  rw [zero_add] at hr hd
  apply Powers.affine Q.Q _ _ lam
  intro β hβ
  obtain ⟨N,hn,hN⟩ := along hr hd (Q.integral γ.prop) (lam+β)
  have hline (n : ℕ) :
      (⇑(lam+β+N • γ.val) + n • ⇑γ.val : B.h → ℂ)^d ∈ Q.samples lam d := by
    have he := R.dominant_shift hn hN (Q.integral γ.prop) hd n
    have e : lam+β+N • γ.val+n • γ.val = lam+(β+N • γ.val+n • γ.val) := by abel
    refine Submodule.subset_span ⟨⟨_,Q.Q.add_mem (Q.Q.add_mem hβ (Q.Q.nsmul_mem γ.prop N))
      (Q.Q.nsmul_mem γ.prop n)⟩,e ▸ he.1,e ▸ he.2,?_⟩
    exact congrArg (fun v : B.Weight ↦ (⇑v : B.h → ℂ)^d) e.symm
  have e := Powers.line _ hline (-(N:ℂ))
  rw [neg_smul,Nat.cast_smul_eq_nsmul] at e
  change (⇑(lam+β) + N • ⇑γ.val + -(N • ⇑γ.val) : B.h → ℂ)^d ∈ _ at e
  rwa [add_neg_cancel_right] at e

end Lattice
end BMSZ.Counting.Continuation.AV.Flag.Roots
