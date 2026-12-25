import CombUnipotent.MYD.DException

/-! # Recovering the multiset in (11.4) from its signature and parity -/

deriving instance ReflBEq for DRCSymbol
deriving instance LawfulBEq for DRCSymbol
namespace PBP
variable {τ σ : PBP}

theorem count_excess (f : ℕ → ℕ → DRCSymbol) (x : DRCSymbol) (a n : ℕ) :
    ((List.range n).map fun k ↦ f (a+k) 0).count x = countCol0 f x a n := by
  simp only [List.count_eq_length_filter,List.filter_map,List.length_map,countCol0]
  congr 2
  funext k
  rw [Bool.eq_iff_iff]; simp

theorem count_excessB (τ : PBP) (x : DRCSymbol) :
    τ.excessB.count x = countCol0 τ.Q.paint x (τ.P.shape.colLen 0) τ.tailLen_B :=
  count_excess _ _ _ _

theorem count_excessD (τ : PBP) (x : DRCSymbol) :
    τ.excessD.count x = countCol0 τ.P.paint x (τ.Q.shape.colLen 0) τ.tailLen_D :=
  count_excess _ _ _ _

theorem excessB_no_c (hg : IsB τ.γ) : .c ∉ τ.excessB := by
  intro h
  obtain ⟨i,_,hi,he⟩ := excessB_mem.mp h
  exact τ.Q_col0_no_c_of_B hg (YoungDiagram.mem_iff_lt_colLen.mpr hi) he

theorem HasTail.count_c (h : τ.HasTail) : τ.paperTailSymbols.count .c ≤ 1 := by
  rcases h with ⟨hg,_⟩|⟨hg,_⟩
  · rw [full_B hg,List.count_cons,List.count_eq_zero.mpr (excessB_no_c hg)]
    split <;> decide
  · simp only [paperTailSymbols,hg]
    split
    · rename_i hc
      have := List.count_eq_zero.mpr ((correctD_iff τ).mp hc).2
      rw [List.count_cons_self]
      have : τ.excessD.tail.count .c ≤ τ.excessD.count .c := List.count_tail_le
      omega
    · rw [count_excessD]
      exact countCol0_le_one_of_unique _ _ _ _ (τ.col_c_P 0)

theorem extra_d_B (he : τ.tailExtraB = .d) :
    0 < τ.P.shape.colLen 0 ∧ τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .d := by
  dsimp only [tailExtraB] at he
  split_ifs at he; grind

theorem HasTail.count_d (h : τ.HasTail) : τ.paperTailSymbols.count .d ≤ 1 := by
  rcases h with ⟨hg,_⟩|⟨hg,_⟩
  · rw [full_B hg,List.count_cons]
    by_cases he : τ.tailExtraB = .d
    · have hn : .d ∉ τ.excessB := by
        intro hm
        obtain ⟨i,hi,_,hi'⟩ := excessB_mem.mp hm
        obtain ⟨hp,hb⟩ := extra_d_B he
        have := τ.col_d_Q 0 _ _ hi' hb
        omega
      rw [List.count_eq_zero.mpr hn]
      split <;> decide
    · simp only [beq_iff_eq,he,↓reduceIte,Nat.add_zero,count_excessB]
      exact countCol0_le_one_of_unique _ _ _ _ (τ.col_d_Q 0)
  · have hd : τ.excessD.count .d ≤ 1 := by
      rw [count_excessD]
      exact countCol0_le_one_of_unique _ _ _ _ (τ.col_d_P 0)
    simp only [paperTailSymbols,hg]
    split
    · simp only [List.count_cons,beq_iff_eq,reduceCtorEq,↓reduceIte,Nat.add_zero]
      exact List.count_tail_le.trans hd
    · exact hd

theorem tail_contrib_counts (l : List DRCSymbol) (hn : .dot ∉ l) :
    (l.map DRCSymbol.tailContrib).sum =
      (2 * (l.count .r : ℤ) + l.count .c + l.count .d,
       2 * (l.count .s : ℤ) + l.count .c + l.count .d) := by
  induction l with
  | nil => simp; rfl
  | cons x l ih =>
    simp only [List.mem_cons,not_or] at hn
    rw [List.map_cons,List.sum_cons,ih hn.2]
    cases x <;> simp [DRCSymbol.tailContrib,Prod.ext_iff] at hn ⊢ <;> omega

theorem paperTailSignature_counts (τ : PBP) :
    τ.paperTailSignature =
      (2 * (τ.paperTailSymbols.count .r : ℤ) + τ.paperTailSymbols.count .c + τ.paperTailSymbols.count .d,
       2 * (τ.paperTailSymbols.count .s : ℤ) + τ.paperTailSymbols.count .c + τ.paperTailSymbols.count .d) :=
  tail_contrib_counts _ τ.paperTail_no_dot

/-- The presence of d determines its count. The parity of either signature
coordinate then determines the count of c. -/
theorem HasTail.perm (ht : τ.HasTail) (hs : σ.HasTail)
    (hsig : τ.paperTailSignature = σ.paperTailSignature) (he : τ.epsilon = σ.epsilon) :
    τ.paperTailSymbols.Perm σ.paperTailSymbols := by
  have hd : 0 < τ.paperTailSymbols.count .d ↔ 0 < σ.paperTailSymbols.count .d := by
    rw [List.count_pos_iff,List.count_pos_iff,d_mem_iff ht,d_mem_iff hs,he]
  rw [paperTailSignature_counts,paperTailSignature_counts,Prod.mk.injEq] at hsig
  have := ht.count_d
  have := hs.count_d
  have := ht.count_c
  have := hs.count_c
  apply List.perm_iff_count.mpr
  intro x
  cases x
  · rw [List.count_eq_zero.mpr τ.paperTail_no_dot,List.count_eq_zero.mpr σ.paperTail_no_dot]
  all_goals omega

theorem HasTail.perm_iff (ht : τ.HasTail) (hs : σ.HasTail) :
    τ.paperTailSymbols.Perm σ.paperTailSymbols ↔
      τ.paperTailSignature = σ.paperTailSignature ∧ τ.epsilon = σ.epsilon := by
  refine ⟨fun h ↦ ⟨(h.map DRCSymbol.tailContrib).sum_eq,?_⟩,fun ⟨h,e⟩ ↦ ht.perm hs h e⟩
  have he : τ.epsilon = 0 ↔ σ.epsilon = 0 := by
    rw [← d_mem_iff ht,← d_mem_iff hs,h.mem_iff]
  omega

end PBP
