import CombUnipotent.Annihilator.AdNilpotent
import CombUnipotent.Annihilator.ExponentialQuadratic
import CombUnipotent.Annihilator.RootPath

/-! # The inner reflection on a full reductive Cartan

Use the same three quadratic strings as the trace argument, now on the
Lie algebra itself with finite exponentials and their automorphisms.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module
open scoped Classical

variable {D : LieData} {B : Flag D}

theorem Flag.Roots.inner_reflection (R : B.Roots) (α : R.positive) :
    ∃ (f : D.L) (k : ℕ) (w : D.L ≃ₗ⁅ℂ⁆ D.L), B.HasRoot (-α.val) f ∧
      (LieAlgebra.ad ℂ D.L f)^k = 0 ∧ D.Inner w.toLinearEquiv.toLinearMap ∧
      ∀ H : B.h, w H.val = (R.dualReflect α H).val := by
  obtain ⟨e,f,he,hf,hef⟩ := R.root_pair α.val α.prop
  let h := (R.coroot α.val).val
  have h1 : ⁅h,e⁆ = (2 : ℂ) • e := by rw [he.2 _,R.pair _ α.prop]
  have h2 : ⁅h,f⁆ = -(2 : ℂ) • f := by rw [hf.2 _,LinearMap.neg_apply,R.pair _ α.prop]
  have h3 : ⁅h,-f⁆ = -(2 : ℂ) • (-f) := by rw [lie_neg,h2,smul_neg]
  obtain ⟨n, hn, ne⟩ := D.ad_nilpotent h e (by norm_num) h1
  obtain ⟨k, _, nf⟩ := D.ad_nilpotent h f (by norm_num) h2
  obtain ⟨m, hm, nm⟩ := D.ad_nilpotent h (-f) (by norm_num) h3
  obtain ⟨u, hu⟩ := D.exponential_lie e n ne
  obtain ⟨v, hv⟩ := D.exponential_lie (-f) m nm
  refine ⟨f, k, (u.trans v).trans u, hf, nf, ?_, fun H ↦ ?_⟩
  · refine ⟨[(e,n),(-f,m),(e,n)], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ne
      · exact nm
      · exact ne
    · ext x
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change D.exponential (e,n) (D.exponential (-f,m) (D.exponential (e,n) x)) = u (v (u x))
      rw [hu, hv, hu]
  let a := α.val H
  let X := H.val - a • e
  let Y := X - a • h
  have p1 : D.exponential (e,n) H.val = X := by
    apply D.exponential_quadratic e _ (-(a • e)) 0 _ n hn
    · rw [← lie_skew,he.2]
    · simp
    · simp
    · simp [X,sub_eq_add_neg]
  have p2 : D.exponential (-f,m) X = Y := by
    apply D.exponential_quadratic (-f) _ (-(a • f) - a • h) (a • f) _ m hm
    · unfold X
      rw [neg_lie,lie_sub,lie_smul,← lie_skew f H.val,← lie_skew f e,hef,
        hf.2,LinearMap.neg_apply,neg_smul,neg_neg,smul_neg]
      unfold a h
      abel
    · rw [neg_lie,lie_sub,lie_neg,lie_smul,lie_smul,lie_self,smul_zero,neg_zero,
        ← lie_skew f h,h2]
      module
    · simp
    · unfold Y
      abel
  have p3 : D.exponential (e,n) Y = (R.dualReflect α H).val := by
    apply D.exponential_quadratic e _ (a • e) 0 _ n hn
    · unfold Y X
      rw [lie_sub,lie_sub,lie_smul,lie_smul,lie_self,smul_zero,
        ← lie_skew e H.val,he.2,← lie_skew e h,h1]
      unfold a
      module
    · simp
    · simp
    · change Y + _ + _ = H.val - a • h
      unfold Y X
      abel
  change u (v (u H.val)) = _
  rw [hu, hv, hu, p1, p2, p3]

end BMSZ.Counting.Continuation.AV
