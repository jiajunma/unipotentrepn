import CombUnipotent.Orbit.Reflections
import CombUnipotent.Orbit.InductionCycle

/-!
# Propositions A.6(b) and A.7(b)

Identify the integer coefficient in the signed algorithm with the index
of the actual stabilizer inside the real centralizer of the block.
-/

noncomputable section

namespace BMSZ.Orbit.Parabolic

open LinearMap Module Analysis

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The summand E whose stabilizer is P. -/
def axis (U V W : Type*) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] : Submodule ℂ (U × V × W) := range (inl ℂ U (V × W))

theorem mem_axis {x : U × V × W} : x ∈ axis U V W ↔ x.2 = 0 := by
  rw [axis,range_inl,Submodule.mem_fst]

theorem dim_axis [FiniteDimensional ℂ U] :
    finrank ℂ (axis U V W) = finrank ℂ U := by
  have he := (inl ℂ U (V × W)).finrank_range_add_finrank_ker
  rw [ker_eq_bot.mpr (show Function.Injective (inl ℂ U (V × W)) from inl_injective),finrank_bot,add_zero] at he
  exact he

/-- The total classical space in the prescribed Witt coordinates.
Only reality of X and stability of E under J are needed. -/
structure RealBlock (P : Parabolic U V W) (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (o : Bool) (H : ClassicalSpace (U × V × W)) : Prop extends P.Representative C D o where
  form : ∀ x y, H.B x y = witt C D x y
  symmetry : H.ε = C.ε
  real : H.IsReal P.block
  stable : ∀ x ∈ axis U V W, H.J x ∈ axis U V W

variable {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {o : Bool} {H : ClassicalSpace (U × V × W)}

theorem axis_zero (P : Parabolic U V W) : axis U V W ≤ level P.block 0 := by
  rw [level_zero]
  rintro _ ⟨x,rfl⟩
  simp

namespace RealBlock

variable (h : P.RealBlock C D o H)
include h

theorem lie : P.block ∈ H.g := by
  intro x y
  rw [h.form,h.form]
  exact h.skew x y

theorem null_axis {x y : U × V × W} (hx : x ∈ axis U V W) (hy : y.2.2 = 0) :
    H.B x y = 0 := by
  rw [h.form,witt,mem_axis.mp hx,hy]
  simp

theorem iso_zero (x y : U × V × W) (hx : (P.block^0) x ∈ axis U V W)
    (hy : (P.block^0) y ∈ axis U V W) : H.B ((P.block^0) x) y = 0 :=
  h.null_axis hx (congrArg Prod.snd (mem_axis.mp (show y ∈ axis U V W from hy)))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]

theorem axis_one (hk : finrank ℂ U < finrank ℂ (ker P.N)) :
    axis U V W ≤ level P.block 1 := by
  have hs : (ker P.N).map P.A = ⊤ := by
    rcases h.branch with h₁|h₂
    · have hd := h.dim_residual
      rw [h₁.1,finrank_bot] at hd
      omega
    · exact h₂.1
  rw [level_one]
  refine le_inf (by rw [← level_zero]; exact axis_zero P) ?_
  rintro _ ⟨u,rfl⟩
  obtain ⟨v,hv,he⟩ := (show u ∈ (ker P.N).map P.A by rw [hs]; trivial)
  exact ⟨(0,v,0),by simp [he,mem_ker.mp hv]⟩

variable [FiniteDimensional ℂ W]

theorem iso_one (hk : finrank ℂ U < finrank ℂ (ker P.N)) (x y : U × V × W)
    (hx : (P.block^1) x ∈ axis U V W) (hy : (P.block^1) y ∈ axis U V W) :
    H.B ((P.block^1) x) y = 0 := by
  apply h.null_axis hx
  rw [pow_one,mem_axis,block_apply] at hy
  have he : P.N y.2.1 + P.S y.2.2 = 0 := congrArg Prod.fst hy
  have hs : P.S y.2.2 = 0 := Submodule.disjoint_def.mp h.images _
    ⟨-y.2.1,by rw [map_neg,eq_neg_of_add_eq_zero_left he,neg_neg]⟩ ⟨_,rfl⟩
  have hz := Submodule.finrank_eq_zero.mp (h.dim_ker_S.trans (Nat.sub_eq_zero_of_le hk.le))
  exact (ker_eq_bot.mp hz) (by rw [hs,map_zero])

/-- Formula (A.9), including equality at the boundary. -/
theorem prop_A_6_b (hk : finrank ℂ (ker P.N) ≤ finrank ℂ U) :
    orbitIndex H P.block (axis U V W) =
      if o then 1 + (finrank ℂ U - finrank ℂ (ker P.N)) % 2 else 1 := by
  have hd := h.triple
  rw [collapsed,ite_eq_left hk] at hd
  split at hd
  · rename_i he
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    have hs : H.ε = 1 := by rw [h.symmetry,h.sign,he.1]; rfl
    rw [ite_eq_left he.1,he.2]
    have hc := congrArg Triple.a hd
    have hl := congrArg Triple.b hd
    simp only at hc hl
    refine DoubleLevel.index_two_orthogonal
      ⟨h.lie,h.real,h.stable,axis_zero P,by rw [dim_axis]; omega,
        by simp only [dim_axis,Nat.reduceAdd]; omega,?_,h.iso_zero⟩ hs
    intro x y
    change H.B x y = H.B y x
    rw [H.B_swap x y,hs,one_mul]
  · rename_i he
    have hc := congrArg Triple.a hd
    simp only at hc
    rw [index_one H (axis_zero P) (by rw [dim_axis]; omega)]
    simp only [Bool.and_eq_true,beq_iff_eq] at he
    split
    · rename_i ho
      have hn : (finrank ℂ U - finrank ℂ (ker P.N)) % 2 ≠ 1 := fun hh ↦ he ⟨ho,hh⟩
      omega
    · rfl

/-- The same two-dimensional quotient controls the index in A.7(b)
and both signs of the length-two pair in the last line of (9.37). -/
theorem symplectic_level (hk : finrank ℂ U < finrank ℂ (ker P.N)) (ho : o = false)
    (he : (finrank ℂ (ker P.N) - finrank ℂ U) % 2 = 1) :
    DoubleLevel H P.block (axis U V W) 1 := by
  have hd := h.triple
  simp [collapsed,not_le.mpr hk,ho,he] at hd
  have hs : H.ε = -1 := by rw [h.symmetry,h.sign,ho]; rfl
  have hr := h.rank_two_formula
  rw [h.dim_radical,h.dim_residual,ho,he] at hr
  have hu := P.N.finrank_range_add_finrank_ker
  have ht := rank_step P.block 2
  rw [h.rank_tail h.disjoint 0,show powerRank P.N (0+1) = finrank ℂ (range P.N) by
    rw [powerRank,pow_one]] at ht
  have hp : 0 < finrank ℂ U := by simp only [Bool.false_eq_true,↓reduceIte] at hr; omega
  refine ⟨h.lie,h.real,h.stable,h.axis_one hk,by rw [dim_axis]; omega,
    by simp only [dim_axis,Nat.reduceAdd]; omega,?_,h.iso_one hk⟩
  intro x y
  rw [pow_one,eq_neg_of_add_eq_zero_left (h.lie x y),H.B_swap (P.block y) x,hs,
    neg_one_mul,neg_neg]

/-- The omitted calculation in Proposition A.7(b). -/
theorem prop_A_7_b (hk : finrank ℂ U < finrank ℂ (ker P.N)) :
    orbitIndex H P.block (axis U V W) =
      if o then 1 else 1 + (finrank ℂ (ker P.N) - finrank ℂ U) % 2 := by
  have hd := h.triple
  rw [collapsed,ite_eq_right (not_le.mpr hk)] at hd
  split at hd
  · rename_i he
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at he
    have hs : H.ε = -1 := by rw [h.symmetry,h.sign,he.1]; rfl
    rw [he.1,he.2]
    exact (h.symplectic_level hk he.1 he.2).index_two_symplectic hs
  · rename_i he
    have hc := congrArg Triple.b hd
    simp only at hc
    rw [index_one H (h.axis_one hk) (by rw [dim_axis]; omega)]
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at he
    split
    · rfl
    · rename_i ho
      have hn : (finrank ℂ (ker P.N) - finrank ℂ U) % 2 ≠ 1 :=
        fun hh ↦ he ⟨Bool.eq_false_iff.mpr ho,hh⟩
      omega

theorem multiplicity {s : Kind} {xs : DualPart} (ho : orthogonal s = o)
    (hc : HasColumns P.N xs) :
    orbitIndex H P.block (axis U V W) =
      SYD.multiplicity s (finrank ℂ U) (first xs) := by
  rw [SYD.multiplicity,ho,hc.first_eq]
  split
  · exact h.prop_A_6_b ‹_›
  · exact h.prop_A_7_b (lt_of_not_ge ‹_›)

/-- Every summand of a single input has the rank sequence and the
centralizer index of the representative in the same complex fibre. -/
theorem support_spec {s : Kind} {E : SYD} {v : SYD.Point} (ho : orthogonal s = o)
    (hc : HasColumns P.N (SYD.cols E)) (he : SYD.Permitted s (finrank ℂ U) E)
    (hv : v ∈ (SYD.inductionMap s (finrank ℂ U) (SYD.basis E)).support) :
    ∃ F : SYD, SYD.point F = v ∧ SYD.Typed s F ∧
      SYD.sig F = SYD.sig E + SYD.eqPair (finrank ℂ U) ∧ HasColumns P.block (SYD.cols F) ∧
      SYD.inductionMap s (finrank ℂ U) (SYD.basis E) v = orbitIndex H P.block (axis U V W) := by
  obtain ⟨F,hv',hf,hs,hc',hm⟩ := he.induction_spec hv
  refine ⟨F,hv',hf,hs,?_,?_⟩
  · rw [hc',induceComplex,ho]; exact h.columns hc
  · rw [h.multiplicity ho hc,SYD.first_cols,hm]

theorem coefficient {s : Kind} {E : SYD} {c p : Signs} {m : SYD.Cycle} (ho : orthogonal s = o)
    (hc : HasColumns P.N (SYD.cols E)) (he : SYD.Permitted s (finrank ℂ U) E)
    (hm : SYD.Over s (SYD.cols E) p m) (ha : c ∈ SYD.choices s (finrank ℂ U) E) :
    SYD.inductionMap s (finrank ℂ U) m (SYD.point (SYD.term s (finrank ℂ U) E c)) =
      m (SYD.point E) * orbitIndex H P.block (axis U V W) := by
  rw [h.multiplicity ho hc,SYD.first_cols,hm.coefficient he ha]

end RealBlock
end BMSZ.Orbit.Parabolic
