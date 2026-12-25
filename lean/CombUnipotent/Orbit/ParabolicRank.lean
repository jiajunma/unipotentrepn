import CombUnipotent.Orbit.ParabolicForm
import CombUnipotent.Orbit.SignedInduction

/-!
# From representatives in Appendix A to the three columns of §9.6

Here the dimensions required by (9.34) and both parity changes are
deduced from the actual linear maps. The choice of a representative of
each open orbit remains a separate geometric question.
-/

noncomputable section

namespace BMSZ.Orbit

open LinearMap Module Analysis

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem HasColumns.first_eq [FiniteDimensional ℂ V] {N : Module.End ℂ V} {xs : DualPart}
    (h : HasColumns N xs) : first xs = finrank ℂ (ker N) := by
  rw [first,h.height,column,pow_zero,show (1 : Module.End ℂ V) = LinearMap.id from rfl,
    range_id,inf_top_eq]

namespace Parabolic

variable {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}

theorem Compatible.dual_dim [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (h : P.Compatible C D) : finrank ℂ W = finrank ℂ U := by
  have hi : Function.Injective D := ker_eq_bot.mp <| eq_bot_iff.mpr fun u hu ↦
    h.perfect u (fun w ↦ LinearMap.congr_fun (mem_ker.mp hu) w)
  have hj : Function.Injective D.flip := ker_eq_bot.mp <| eq_bot_iff.mpr fun w hw ↦
    h.dual w (fun u ↦ LinearMap.congr_fun (mem_ker.mp hw) u)
  have hl : finrank ℂ W ≤ finrank ℂ (Dual ℂ U) := finrank_le_finrank_of_injective hj
  have hr : finrank ℂ U ≤ finrank ℂ (Dual ℂ W) := finrank_le_finrank_of_injective hi
  rw [Subspace.dual_finrank_eq] at hl hr
  exact le_antisymm hl hr

/-- The two alternatives of (A.8) and (A.11). In the latter case the kernel
is regular and misses the radical of ker X₀. Neither inequality on dimensions
needs to be imposed. -/
structure Representative (P : Parabolic U V W) (C : ClassicalSpace V)
    (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ) (o : Bool) : Prop extends P.Compatible C D where
  sign : C.ε = if o then 1 else -1
  images : Disjoint (range P.N) (range P.S)
  branch :
    (P.residual = ⊥ ∧ P.Extended ∧ RegularForm (!o) (P.corner D) (ker P.S)) ∨
    ((ker P.N).map P.A = ⊤ ∧ Disjoint (ker P.A) (radical C.B (ker P.N)) ∧
      RegularForm o C.B P.residual ∧ P.T = 0)

namespace Representative

variable {o : Bool} {xs : DualPart} (h : P.Representative C D o)
include h

theorem extended : P.Extended := by
  rcases h.branch with h₁|h₂
  · exact h₁.2.1
  · rw [Extended,h₂.2.2.2,ker_zero,sup_top_eq]

theorem splits : P.Split := h.toCompatible.split h.extended h.images

variable [FiniteDimensional ℂ V]

theorem disjoint : Disjoint P.residual (range P.N) := by
  rcases h.branch with h₁|h₂
  · rw [h₁.1]; exact disjoint_bot_left
  · have hr := h₂.2.1
    rw [radical,orthogonal_ker h.middle] at hr
    rw [residual,disjoint_iff,inf_comm (ker P.N),inf_assoc]
    exact hr.eq_bot

theorem dim_middle :
    finrank ℂ (range P.middle) = finrank ℂ V - finrank ℂ P.residual := by
  rw [h.toCompatible.range_middle,BilinForm.finrank_orthogonal C.nondegenerate]

variable [FiniteDimensional ℂ U]

theorem bound (hc : HasColumns P.N xs) : second xs ≤ finrank ℂ U := by
  have hi : Disjoint (ker P.A) (radical C.B (ker P.N)) := by
    rw [radical,orthogonal_ker h.middle,disjoint_iff,← inf_assoc,inf_comm (ker P.A)]
    exact h.disjoint.eq_bot
  have hm := dim_image (radical C.B (ker P.N)) P.A
  rw [hi.eq_bot,finrank_bot,add_zero,dim_radical_ker h.middle hc] at hm
  exact hm ▸ Submodule.finrank_le _

theorem dim_residual :
    finrank ℂ P.residual = finrank ℂ (ker P.N) - finrank ℂ U := by
  have hr := dim_image (ker P.N) P.A
  rw [inf_comm,← residual] at hr
  have hl := Submodule.finrank_le ((ker P.N).map P.A)
  rcases h.branch with h₁|h₂
  · rw [h₁.1,finrank_bot] at hr ⊢
    omega
  · rw [h₂.1,finrank_top] at hr
    omega

/-- Dimension of V_S in A.2, using its image in V₀/R₀. -/
theorem dim_VS :
    finrank ℂ (P.residual.map (radical C.B (ker P.N)).mkQ) =
      finrank ℂ (ker P.N) - finrank ℂ U := by
  have hdis : Disjoint P.residual (radical C.B (ker P.N)) := by
    rw [radical,orthogonal_ker h.middle]
    exact h.disjoint.mono_right inf_le_right
  have hi := dim_image P.residual (radical C.B (ker P.N)).mkQ
  rw [Submodule.ker_mkQ,hdis.symm.eq_bot,finrank_bot,add_zero,h.dim_residual] at hi
  exact hi

theorem dim_radical :
    finrank ℂ (radical C.B P.residual) =
      if o then 0 else (finrank ℂ (ker P.N) - finrank ℂ U) % 2 := by
  rw [← h.dim_residual]
  rcases h.branch with h₁|h₂
  · rw [h₁.1,radical,bot_inf_eq,finrank_bot]; simp
  · apply h₂.2.2.1.dim
    intro ho x y
    rw [C.B_swap y x,h.sign,ho]
    simp

variable [FiniteDimensional ℂ W]

theorem dim_ker_S :
    finrank ℂ (ker P.S) = finrank ℂ U - finrank ℂ (ker P.N) := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (range P.N) (range P.S)
  rw [← range_middle,h.dim_middle,h.images.eq_bot,finrank_bot,h.dim_residual] at hr
  have ha := P.N.finrank_range_add_finrank_ker
  have hb := P.S.finrank_range_add_finrank_ker
  rw [h.dual_dim] at hb
  omega

theorem dim_topKernel :
    finrank ℂ P.topKernel = if o then (finrank ℂ U - finrank ℂ (ker P.N)) % 2 else 0 := by
  rw [← h.dim_ker_S]
  rcases h.branch with h₁|h₂
  · have ha := h₁.2.2.dim (by
      intro ho x y
      have hs := h.corner x y
      rw [h.sign,show o = true by simpa using ho] at hs
      simp only [↓reduceIte,one_mul] at hs
      exact eq_neg_of_add_eq_zero_left hs)
    rw [h.corner_radical h.extended] at ha
    cases o <;> exact ha
  · have hsur := Submodule.finrank_map_le P.A (ker P.N)
    rw [h₂.1,finrank_top] at hsur
    have hz := Submodule.finrank_eq_zero.mp (h.dim_ker_S.trans (Nat.sub_eq_zero_of_le hsur))
    rw [topKernel,hz,bot_inf_eq,finrank_bot]; simp

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] in
theorem rank_two_formula :
    powerRank P.block 2 + finrank ℂ (radical C.B P.residual) + finrank ℂ P.residual =
      finrank ℂ V := by
  have he := P.rank_two
  rw [h.toCompatible.range_middle,← radical,BilinForm.finrank_orthogonal C.nondegenerate] at he
  rw [he,Nat.sub_add_cancel (Submodule.finrank_le _)]

/-- The three heights, including the two exceptional one-box moves. -/
theorem triple : collapsed o (finrank ℂ U) (finrank ℂ (ker P.N)) =
    ⟨column P.block 0,column P.block 1,column P.block 2⟩ := by
  have ha := rank_step P.block 0
  have hb := rank_step P.block 1
  have hc := rank_step P.block 2
  have hd := h.rank_two_formula
  have he := P.N.finrank_range_add_finrank_ker
  have hf := h.splits.column_one
  rw [rank_zero,finrank_prod,finrank_prod,h.dual_dim] at ha
  rw [h.rank_tail h.disjoint 0,show powerRank P.N (0+1) = finrank ℂ (range P.N) by rw [powerRank,pow_one]] at hc
  rw [h.dim_radical,h.dim_residual] at hd
  rw [h.dim_residual,h.dim_topKernel] at hf
  simp only [Nat.reduceAdd] at ha hb
  have hz : column P.block 0 = finrank ℂ (ker P.block) := by
    rw [column,pow_zero,show (1 : Module.End ℂ (U × V × W)) = LinearMap.id from rfl,
      range_id,inf_top_eq]
  cases o <;> simp only [Bool.false_eq_true,↓reduceIte] at hd hf <;>
    simp [collapsed] <;> split_ifs <;> simp <;> omega

/-- Matrix proof of the corrected column calculation following (9.35). -/
theorem columns (hc : HasColumns P.N xs) :
    HasColumns P.block (induce o (finrank ℂ U) xs) := by
  rw [induce,hc.first_eq,h.triple,Triple.cols]
  have ht (j : ℕ) : powerRank P.block (j+3) = (xs.tail.drop j).sum := by
    rw [h.rank_tail h.disjoint,hc,← List.drop_one,List.drop_drop,Nat.add_comm 1]
  intro i
  match i with
  | 0 =>
    rw [rank_step P.block 0,rank_step P.block 1,rank_step P.block 2,ht 0]
    simp
  | 1 =>
    rw [rank_step P.block 1,rank_step P.block 2,ht 0]
    simp
  | 2 =>
    rw [rank_step P.block 2,ht 0]
    simp
  | j+3 => simpa only [List.drop_succ_cons] using ht j

theorem weight {s : Kind} (ho : orthogonal s = o) (hc : HasColumns P.N xs) :
    SYD.multiplicity s (finrank ℂ U) (first xs) =
      1 + finrank ℂ P.topKernel + finrank ℂ (radical C.B P.residual) := by
  rw [SYD.multiplicity,ho,hc.first_eq,h.dim_topKernel,h.dim_radical]
  split_ifs <;> omega

/-- The signed algorithm and every Appendix A block have identical power
ranks after forgetting signs. -/
theorem signed_columns {s : Kind} {E : SYD} {c : Signs} (ho : orthogonal s = o)
    (hc : HasColumns P.N (SYD.cols E)) (hp : SYD.Permitted s (finrank ℂ U) E)
    (hv : c ∈ SYD.choices s (finrank ℂ U) E) :
    HasColumns P.block (SYD.cols (SYD.term s (finrank ℂ U) E c)) := by
  rw [(hp.term_spec hv).2.2,induceComplex,ho]
  exact h.columns hc

end Representative
end Parabolic
end BMSZ.Orbit
