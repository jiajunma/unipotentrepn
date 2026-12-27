import CombUnipotent.MYD.ThetaCoeffKernel

/-! # Injectivity and survival on the ordinary source fibres -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open BMSZ.Analysis SYD _root_.ILS
variable {γ : RootType} {E : ILS} {xs : DualPart} {w z : Signs} {k : ℕ}

/-- A nonempty ordinary orthogonal fibre contains a diagram with
no positive marking at length one. -/
theorem no_positive_head {s : Kind} (hs : free s) (hv : (markedFibre s xs w).Nonempty) :
    ∃ E : ILS, generator E ∈ markedFibre s xs w ∧ (mark E).1 ≤ 0 ∧ (mark E).2 ≤ 0 := by
  obtain ⟨_,E,he,hc,hz,rfl⟩ := hv
  cases E with
  | nil => exact ⟨[],⟨[],he,hc,hz,rfl⟩,le_rfl,le_rfl⟩
  | cons a E =>
    let u : ℤ × ℤ := (-((a.1.natAbs : ℕ) : ℤ),-((a.2.natAbs : ℕ) : ℤ))
    have hu : ILS.unmark (u :: E) = ILS.unmark (a :: E) := by
      simp only [unmark_cons,u,absPair,Int.natAbs_neg,Int.natAbs_natCast]
    have ht : Typed s (u :: E) := ⟨allowed_free hs _,he.2⟩
    refine ⟨u :: E,⟨_,ht,by rwa [hu],by rwa [hu],rfl⟩,?_⟩
    change u.1 ≤ 0 ∧ u.2 ≤ 0
    simp [u]

/-- A C or M lift is injective on the entire source span exactly when the
defect is zero or there are no source diagrams. -/
theorem cm_injOn_iff (hm : γ = .C ∨ γ = .M)
    (hp : Partition false xs) (hr : RowOK (ordinary γ) z) (hz : z.1+z.2 = xs.sum) (w : Signs) :
    let δ := w.1 + w.2 - xs.tail.sum
    Set.InjOn (cm γ (γ.cmExponent (intPair w)) δ (diagonal xs))
      (Submodule.span ℤ (sourceFibre γ xs w) : Set MarkedCycle) ↔
      δ = 0 ∨ sourceFibre γ xs w = ∅ := by
  intro δ
  rw [(cm_matrix hm hp hr hz w).injOn_iff]
  constructor
  · intro hi
    by_cases he : sourceFibre γ xs w = ∅
    · exact Or.inr he
    have hs : free (ordinary γ).dual := by rcases hm with rfl|rfl <;> exact ⟨rfl,rfl⟩
    obtain ⟨E,hE,hx,hy⟩ := no_positive_head hs (Set.ne_empty_iff_nonempty.mp he)
    have := (cm_ne_zero hm hp _ _ _).mp (hi E hE)
    exact Or.inl (by unfold δ; omega)
  · rintro (hd|he) E hE
    · apply (cm_ne_zero hm hp _ _ _).mpr
      unfold δ at hd; omega
    · rw [he] at hE
      contradiction

/-- In an orthogonal lift the balanced truncation never fails on the
correct descended shape. The new pair alone controls nonvanishing. -/
theorem bd_truncation (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hp : xs.SortedGE) (he : Typed (ordinary γ).dual E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail)) :
    E.contains ((k : ℤ),k) := by
  have hn : ¬free (ordinary γ).dual := by
    rcases ho with rfl|rfl|rfl <;> simp [free,oddFree,ordinary,Kind.dual]
  have ha := he.head.2.resolve_left hn
  have hh : (hd E.unmark).1 = (hd E.unmark).2 := by
    rcases ho with rfl|rfl|rfl <;> exact he.signed.head
  have h₁ : first (cols E.unmark) = first (DualPart.addFirst (2*k) xs.tail) := hs 0
  have h₂ : second (cols E.unmark) = second (DualPart.addFirst (2*k) xs.tail) := hs 1
  rw [first_cols,first_addFirst,rows_split E.unmark,← abs_mark] at h₁
  rw [second_cols,← first_tail,tail_addFirst,first_tail] at h₂
  rw [← abs_mark] at hh
  have hle := second_le_first hp.pairwise.tail.sortedGE
  simp only [absPair] at hh h₁
  cases E with
  | nil =>
    rw [show mark [] = (0,0) from rfl] at h₁
    simp only [ILS.contains,Prod.ext_iff]; omega
  | cons x E =>
    rw [show mark (x :: E) = x from rfl] at ha hh h₁
    simp only [ILS.contains]; omega

theorem bd_survival (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hp : xs.SortedGE) (he : Typed (ordinary γ).dual E)
    (hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail))
    (hw : sig E.unmark = w) :
    bdCorrected γ z.1 z.2 k (generator E) ≠ 0 ↔
      w.1 + (fc E.unmark).2 ≤ z.1 + 2*k ∧ w.2 + (fc E.unmark).1 ≤ z.2 + 2*k := by
  have hc := bd_truncation ho hp he hs
  have hb := base_cut (a := (k,k)) hc
  have hl : k ≤ (mark E).1.toNat ∧ k ≤ (mark E).2.toNat := by
    cases E with
    | nil =>
      rw [show mark [] = (0,0) from rfl]
      simp only [ILS.contains,Prod.ext_iff] at hc; omega
    | cons x E =>
      rw [show mark (x :: E) = x from rfl]
      simp only [ILS.contains] at hc; omega
  rw [bd_ne_zero ho,and_iff_right hl.1,and_iff_right hl.2,Prod.le_def]
  simp only [base,hw,intPair,eqPair,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at hb ⊢
  omega

end BMSZ.Orbit.MYD.Theta
