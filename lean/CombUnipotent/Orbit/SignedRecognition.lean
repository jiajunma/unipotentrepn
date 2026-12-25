import CombUnipotent.Orbit.InductionCycle

/-!
# Recognizing the signed output from the intrinsic row data

To recover the short rows we need only the signature, the three columns,
a bound at length three, and indefiniteness when the new row pair at
length two has size two in the exceptional symplectic case.
-/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)

variable {s : Kind} {k : ℕ} {E F : SYD} {a b c : Signs}

theorem fc_sig_congr (h : point E = point F) : fc E = fc F ∧ sig E = sig F := by
  induction E generalizing F with
  | nil =>
    induction F with
    | nil => exact ⟨rfl,rfl⟩
    | cons a F ih =>
      have ha : (0,0) = a := point_head h
      subst a
      obtain ⟨hf,hs⟩ := ih (point_tail h)
      simp [fc,sig] at hf hs ⊢
      rw [← hf,← hs]
      simp
  | cons a E ih =>
    obtain ⟨hf,hs⟩ := ih (point_tail h)
    have ha := point_head h
    cases F with
    | nil =>
      change a = (0,0) at ha
      subst a
      simp [fc,sig] at hf hs ⊢
      rw [hf,hs]
      simp
    | cons b F =>
      change a = b at ha
      subst b
      simp only [List.tail_cons] at hf hs
      simp only [fc,sig,hf,hs,and_self]

theorem first_three (F : SYD) (ht : ∀ j, value F (j+3) = value E (j+1)) :
    point F = point (hd F :: hd F.tail :: hd F.tail.tail :: E.tail) := by
  apply point_eq.mpr
  rintro (_|_|_|j)
  · rfl
  · simp
  · simp
  · simpa using ht j

theorem rows_of_three (F : SYD) (ht : ∀ j, value F (j+3) = value E (j+1)) :
    rows F.tail.tail.tail = rows E.tail := by
  apply rows_congr
  apply point_eq.mpr
  intro j
  simpa using ht j

theorem signature_three (he : sig (a :: b :: c :: E.tail) = sig E + eqPair k) :
    a.1 + b.1 + b.2 + c.1 + c.2 + rows E.tail + c.1 = (hd E).1 + k ∧
    a.2 + b.1 + b.2 + c.1 + c.2 + rows E.tail + c.2 = (hd E).2 + k := by
  rw [sig_pair,sig_split E] at he
  simp only [sig,rows,Prod.mk_add_mk,Prod.mk.injEq,eqPair] at he
  omega

/-- The arithmetic reconstruction in the four branches of (9.36)-(9.37). -/
theorem recognize_three (h : Permitted s k E)
    (ha : RowOK s a) (hb : RowOK s.dual b)
    (hd : c ≤ hd E) (he : sig (a :: b :: c :: E.tail) = sig E + eqPair k)
    (hh : ⟨a.1+a.2+(b.1+b.2+(c.1+c.2+rows E.tail)),b.1+b.2+(c.1+c.2+rows E.tail),
      c.1+c.2+rows E.tail⟩ = collapsed (oddFree s) k (rows E))
    (hm : k < rows E → b.1 = b.2) :
    ∃ z ∈ choices s k E, a :: b :: c :: E.tail = term s k E z := by
  have hp := h.positive
  obtain ⟨hs₁,hs₂⟩ := signature_three he
  have hr := rows_split E
  obtain ⟨hd₁,hd₂⟩ := hd
  by_cases hu : rows E ≤ k
  · by_cases ho : oddFree s
    · refine ⟨eqPair ((k - rows E)/2),by simp [choices,hu,ho],?_⟩
      simp [RowOK,ho] at hb
      simp [collapsed,hu,ho] at hh
      simp [term,changeRows,hu,ho,Change.apply,eqPair,Prod.ext_iff]
      split at hh <;> simp only [Triple.mk.injEq] at hh <;> omega
    · simp [collapsed,hu,ho] at hh
      refine ⟨b,?_,?_⟩
      · rw [choices,ite_eq_left hu,ite_eq_right ho,mem_splits]
        exact ⟨by omega,⟨by simp [eqPair]; omega,by simp [eqPair]; omega⟩,
          by simpa [RowOK,ho] using hb⟩
      · simp [term,changeRows,hu,ho,Change.apply,Prod.ext_iff]
        omega
  · by_cases ho : oddFree s
    · simp [collapsed,hu,ho] at hh
      refine ⟨a,?_,?_⟩
      · rw [choices,ite_eq_right hu,ite_eq_left ho,mem_splits]
        exact ⟨by omega,⟨by omega,by omega⟩,by simpa [RowOK,ho] using ha⟩
      · simp [term,changeRows,hu,ho,Change.apply,Prod.ext_iff]
        omega
    · refine ⟨eqPair ((rows E-k)/2),by simp [choices,hu,ho],?_⟩
      have hh₁ := h.typed.head
      have hh₂ := hm (not_le.mp hu)
      simp [RowOK,ho] at hh₁ ha
      simp [collapsed,hu,ho] at hh
      simp [term,changeRows,hu,ho,Change.apply,eqPair,Prod.ext_iff]
      split at hh <;> simp only [Triple.mk.injEq] at hh <;> omega


theorem third_cols (F : SYD) : (cols F).getD 2 0 = rows F.tail.tail := by
  rw [← second_cols,← tail_cols]
  cases cols F <;> rfl

theorem Permitted.recognize (h : Permitted s k E) (hf : Typed s F)
    (hs : sig F = sig E + eqPair k)
    (hc : ∀ i, (cols F).getD i 0 = (induceComplex s k (cols E)).getD i 0)
    (ht : ∀ j, value F (j+3) = value E (j+1)) (hd : value F 2 ≤ hd E)
    (hm : k < rows E → (value F 1).1 = (value F 1).2) :
    ∃ z ∈ choices s k E, point F = point (term s k E z) := by
  have he := first_three F ht
  have hs' := (fc_sig_congr he).2.symm.trans hs
  simp only [value_succ,value_zero] at hd hm
  have hc' := signed_compatibility (xs := cols E) (k := k) s (by simpa using h.parity)
  rw [← hc',induce,first_cols,Triple.cols] at hc
  have h₁ := hc 0
  have h₂ := hc 1
  have h₃ := hc 2
  change first (cols F) = (collapsed (oddFree s) k (rows E)).a at h₁
  change second (cols F) = (collapsed (oddFree s) k (rows E)).b at h₂
  change (cols F).getD 2 0 = (collapsed (oddFree s) k (rows E)).c at h₃
  rw [first_cols,rows_split F,rows_split F.tail,rows_split F.tail.tail,
    rows_of_three F ht] at h₁
  rw [second_cols,rows_split F.tail,rows_split F.tail.tail,rows_of_three F ht] at h₂
  rw [third_cols,rows_split F.tail.tail,rows_of_three F ht] at h₃
  obtain ⟨z,hz,hh⟩ := recognize_three h hf.head hf.tail.head hd hs'
    (by rw [h₁,h₂,h₃]) hm
  exact ⟨z,hz,he.trans (congrArg point hh)⟩

end BMSZ.Orbit.SYD
