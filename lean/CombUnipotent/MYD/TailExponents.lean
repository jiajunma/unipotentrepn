import CombUnipotent.MYD.BDInverse
import CombUnipotent.CountingProof.SignatureCounts

/-! # The local polynomials of Counting §10.6

A term records the two exponents. The tail class already encodes
the parity, including the two axes. -/

namespace SignatureCounts

/-- For class d both coordinates are positive. For r,c the first
is positive, and s is the remaining axis. -/
def Range (c : TailClass) (u : Exponent) : Prop :=
  match c with
  | .DD => 0 < u.1 ∧ 0 < u.2
  | .RC => 0 < u.1
  | .SS => u.1 = 0

/-- The extra condition in (11.8) written in exponents. -/
def HasSC (c : TailClass) (u : Exponent) : Prop :=
  if c = .DD then 2 ≤ u.2 else 1 ≤ u.2

theorem mem_shift_nu (u v : Exponent) (n : ℕ) :
    u ∈ shift v (nuTerms n) ↔ v.1 ≤ u.1 ∧ v.2 ≤ u.2 ∧
      u.1 % 2 = v.1 % 2 ∧ u.1 + u.2 + 2 = v.1 + v.2 + 2*n := by
  simp only [shift,nuTerms,List.map_map,Function.comp_def,List.mem_map,List.mem_range,
    Prod.ext_iff]
  constructor
  · rintro ⟨i,hi,h₁,h₂⟩; omega
  · intro h; exact ⟨(u.1-v.1)/2,by omega,by omega⟩

theorem mem_tailD (c : TailClass) (u : Exponent) (k : ℕ) :
    u ∈ (tailD k).get c ↔ u.1 + u.2 = 2*k ∧ Range c u := by
  cases c <;> simp only [tailD,Triple.get,List.mem_append,mem_shift_nu,List.mem_singleton,
    Prod.ext_iff,Range] <;> omega

theorem mem_blocked (c : TailClass) (u : Exponent) {k : ℕ} (hk : 0 < k) :
    u ∈ (blocked k).get c ↔ u ∈ (tailD k).get c ∧ HasSC c u := by
  rw [mem_tailD]
  cases c <;> simp only [blocked,Triple.get,List.mem_append,mem_shift_nu,List.mem_singleton,
    Prod.ext_iff,Range,HasSC,reduceCtorEq,↓reduceIte] <;> omega

theorem mem_singleB (c : TailClass) (u : Exponent) (k : ℕ) :
    u ∈ (singleB k).get c ↔ u.1 + u.2 = 2*k+1 ∧ Range c u := by
  cases c <;> simp only [singleB,Triple.get,List.mem_append,mem_shift_nu,List.mem_singleton,
    Prod.ext_iff,Range] <;> omega

end SignatureCounts

namespace PBP
open SignatureCounts
variable {τ σ : PBP}

/-- Natural exponents of the corrected tail. -/
def tailExp (τ : PBP) : Exponent :=
  (τ.paperTailSignature.1.toNat,τ.paperTailSignature.2.toNat)

theorem tailExp_cast (τ : PBP) :
    ((τ.tailExp.1 : ℤ),(τ.tailExp.2 : ℤ)) = τ.paperTailSignature := by
  rw [paperTailSignature_counts]
  simp [tailExp,paperTailSignature_counts]; omega

theorem tailExp_sum (τ : PBP) : τ.tailExp.1 + τ.tailExp.2 = 2 * τ.paperTailSymbols.length := by
  have h := τ.paperTailSignature_sum
  rw [← tailExp_cast] at h
  omega

theorem HasTail.tailClass_d (ht : τ.HasTail) : tailClass τ = .DD ↔ τ.epsilon = 0 := by
  obtain ⟨x,hx⟩ := ht.symbol
  rw [epsilon_zero_iff_paperTailSymbol_d ht,tailClass,hx]
  cases x <;> decide

theorem HasTail.tailClass_s (ht : τ.HasTail) : tailClass τ = .SS ↔ τ.tailExp.1 = 0 := by
  obtain ⟨x,hx⟩ := ht.symbol
  have he := paperTailSignature_fst_zero_iff ht
  rw [← tailExp_cast,hx] at he
  have hn : x ≠ .dot := fun h ↦ τ.paperTail_no_dot
    (List.argmax_mem (f := DRCSymbol.layerOrd) (show τ.paperTailSymbol = some .dot from h ▸ hx))
  rw [tailClass,hx]
  cases x <;> simp_all

theorem HasTail.same_epsilon (ht : τ.HasTail) (hs : σ.HasTail)
    (he : tailClass τ = tailClass σ) : τ.epsilon = σ.epsilon := by
  have h : τ.epsilon = 0 ↔ σ.epsilon = 0 := by
    rw [← ht.tailClass_d,← hs.tailClass_d,he]
  omega

theorem HasTail.same_class (ht : τ.HasTail) (hs : σ.HasTail)
    (he : τ.epsilon = σ.epsilon) (hp : τ.tailExp = σ.tailExp) :
    tailClass τ = tailClass σ := by
  have h := ht.tailClass_d
  have h' := hs.tailClass_d
  have k := ht.tailClass_s
  have k' := hs.tailClass_s
  cases ht' : tailClass τ <;> cases hs' : tailClass σ <;> grind

theorem HasTail.range (ht : τ.HasTail) : Range (tailClass τ) τ.tailExp := by
  obtain ⟨x,hx⟩ := ht.symbol
  have h := paperTail_bounds ht hx
  rw [← tailExp_cast] at h
  rw [tailClass,hx]
  cases x <;> simp only [Range] at h ⊢ <;> omega

theorem HasTail.hasSC (ht : τ.HasTail) :
    HasSC (tailClass τ) τ.tailExp ↔ .s ∈ τ.paperTailSymbols ∨ .c ∈ τ.paperTailSymbols := by
  have hd := ht.count_d
  have hm : tailClass τ = .DD ↔ 0 < τ.paperTailSymbols.count .d := by
    rw [ht.tailClass_d,List.count_pos_iff,d_mem_iff ht]
  have h := τ.tailExp_cast.trans τ.paperTailSignature_counts
  rw [Prod.mk.injEq] at h
  rw [HasSC,← List.count_pos_iff,← List.count_pos_iff]
  simp only [hm]; split <;> omega

theorem HasTail.mem_tail (ht : τ.HasTail) :
    τ.tailExp ∈ (tailD τ.paperTailSymbols.length).get (tailClass τ) :=
  (mem_tailD _ _ _).mpr ⟨τ.tailExp_sum,ht.range⟩

theorem HasTail.perm_of_class (ht : τ.HasTail) (hs : σ.HasTail)
    (hc : tailClass τ = tailClass σ) (he : τ.tailExp = σ.tailExp) :
    τ.paperTailSymbols.Perm σ.paperTailSymbols := by
  apply ht.perm hs _ (ht.same_epsilon hs hc)
  rw [← τ.tailExp_cast,← σ.tailExp_cast,he]

end PBP
