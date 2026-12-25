import CombUnipotent.Orbit.WeakLift

/-!
# Sums over signatures in the doubling formula

Translate the sum over all intermediate signatures to a sum over
the two augmentation parameters. This includes the quaternionic
evenness restrictions and the factor of two in part (a).
-/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)

variable {s : Kind} {k t n : ℕ} {E : SYD} {a p : Signs}

def signatures (s : Kind) (n : ℕ) := splits s n (eqPair n)

@[simp] theorem mem_signatures :
    a ∈ signatures s n ↔ a.1 + a.2 = n ∧ (quaternionic s → bothEven a) := by
  rw [signatures, mem_splits]
  exact ⟨fun h ↦ ⟨h.1,h.2.2⟩, fun h ↦
    ⟨h.1,⟨h.1 ▸ Nat.le_add_right _ _, h.1 ▸ Nat.le_add_left _ _⟩,h.2⟩⟩

theorem mem_ordinary (ho : quaternionic s = false) :
    a ∈ signatures s n ↔ a.1 + a.2 = n := by simp [ho]

theorem head_not_exceed (ha : a.1 + a.2 = k) : a ≤ eqPair k :=
  ⟨ha ▸ Nat.le_add_right _ _,ha ▸ Nat.le_add_left _ _⟩

noncomputable section

/-- Zero lifts outside the feasible rectangle can be dropped. Inside it,
an intermediate signature is uniquely p+a. -/
theorem translate_sum (s : Kind) (p : Signs) {N m : ℕ} (hn : N = p.1 + p.2 + m)
    (hp : quaternionic s → bothEven p) (f g : Signs → Cycle)
    (hz : ∀ q, ¬p ≤ q → f q = 0)
    (hf : ∀ a ∈ signatures s m, f (p+a) = g a) :
    ∑ q ∈ signatures s N, f q = ∑ a ∈ signatures s m, g a := by
  have he : (∑ q ∈ signatures s N, f q) =
      ∑ q ∈ signatures s N with p ≤ q, f q := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun q hq h ↦
      hz q (fun hl ↦ h (Finset.mem_filter.mpr ⟨hq,hl⟩))
  rw [he]
  symm
  apply Finset.sum_bij' (fun a _ ↦ p+a) (fun q _ ↦ q-p)
  · intro a ha
    obtain ⟨hh,hq⟩ := mem_signatures.mp ha
    refine Finset.mem_filter.mpr ⟨mem_signatures.mpr ⟨?_,?_⟩,le_add _ _⟩
    · simp only [Prod.fst_add, Prod.snd_add]; omega
    · intro he'
      obtain ⟨_,_⟩ := hp he'
      obtain ⟨_,_⟩ := hq he'
      simp only [bothEven, Prod.fst_add, Prod.snd_add]; omega
  · intro q hq
    obtain ⟨h,hl⟩ := Finset.mem_filter.mp hq
    obtain ⟨hh,hq'⟩ := mem_signatures.mp h
    obtain ⟨_,_⟩ := hl
    refine mem_signatures.mpr ⟨?_,?_⟩
    · simp only [Prod.fst_sub, Prod.snd_sub]; omega
    · intro he'
      obtain ⟨_,_⟩ := hp he'
      obtain ⟨_,_⟩ := hq' he'
      simp only [bothEven, Prod.fst_sub, Prod.snd_sub]; omega
  · intro a ha; exact add_sub _ _
  · intro q hq; exact sub_add (Finset.mem_filter.mp hq).2
  · exact fun a ha ↦ (hf a ha).symm

theorem remove_one_sum (s : Kind) (ho : quaternionic s = false) (t : ℕ)
    (b : Signs) (hb : b.1 + b.2 = 1) (f : Signs → Cycle) :
    (∑ a ∈ signatures s (t+1) with b ≤ a, f (a-b)) = ∑ a ∈ signatures s t, f a := by
  symm
  apply Finset.sum_bij' (fun a _ ↦ b+a) (fun q _ ↦ q-b)
  · intro a ha
    have := (mem_ordinary ho).mp ha
    exact Finset.mem_filter.mpr ⟨(mem_ordinary ho).mpr (by
      simp only [Prod.fst_add, Prod.snd_add]; omega), le_add _ _⟩
  · intro q hq
    obtain ⟨hh,h₁,h₂⟩ := Finset.mem_filter.mp hq
    have := (mem_ordinary ho).mp hh
    apply (mem_ordinary ho).mpr
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega
  · intro a _; exact add_sub _ _
  · intro q hq; exact sub_add (Finset.mem_filter.mp hq).2
  · intro a _; rw [add_sub]

theorem sum_signedSplit (s : Kind) (ho : quaternionic s = false) (m : ℕ) (E : SYD) :
    (∑ a ∈ signatures s (m+1), signedSplit (a :: E) basis) =
      (2 : ℤ) • ∑ a ∈ signatures s m, basis ((0,0) :: a :: E) := by
  have hp (a : Signs) : 0 < a.1 ↔ ((1,0) : Signs) ≤ a :=
    ⟨fun h ↦ ⟨h, Nat.zero_le _⟩, fun h ↦ h.1⟩
  have hq (a : Signs) : 0 < a.2 ↔ ((0,1) : Signs) ≤ a :=
    ⟨fun h ↦ ⟨Nat.zero_le _, h⟩, fun h ↦ h.2⟩
  simp only [signedSplit, remove, hd_cons, List.tail_cons, hp, hq, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have he (b : Signs) (hb : b.1 + b.2 = 1) :=
    remove_one_sum s ho m b hb (fun a ↦ basis ((0,0) :: a :: E))
  rw [he (1,0) rfl, he (0,1) rfl, two_smul]

theorem induced_free (ho : oddFree s = false) (hu : rows E ≤ k)
    (hq : quaternionic s → k % 2 = 0 ∧ rows E % 2 = 0) :
    induced s k E = ∑ a ∈ signatures s (k - rows E), basis ((0,0) :: a :: E) := by
  have hw : multiplicity s k (rows E) = 1 := by
    cases s <;> simp [oddFree] at ho
    all_goals
      simp [multiplicity, orthogonal, hu]
    obtain ⟨_,_⟩ := hq rfl
    omega
  have hc : choices s k E = signatures s (k - rows E) := by simp [choices, hu, ho, signatures]
  rw [induced, hc, hw]
  apply Finset.sum_congr rfl
  intro a _
  have he : point (term s k E a) = point ((0,0) :: a :: E) := by
    simpa [term, changeRows, hu, ho, Change.apply, remove] using
      point_cons (point_cons (remove_zero E) a) (0,0)
  rw [he]; rfl

theorem induced_fixed (ho : oddFree s) (hu : k = rows E + 2 * t + n)
    (hn : n ≤ 1) (hq : quaternionic s → n = 0) :
    induced s k E = Finsupp.single (point (eqPair n :: eqPair t :: E)) (1+(n:ℤ)) := by
  have hk : rows E ≤ k := by omega
  have hd : (k - rows E) / 2 = t := by omega
  have hm : (k - rows E) % 2 = n := by omega
  have hw : multiplicity s k (rows E) = 1+n := by
    cases s <;> simp [oddFree] at ho
    all_goals simp [multiplicity, orthogonal, hk, hm]
    exact hq rfl
  have he : point (term s k E (eqPair t)) = point (eqPair n :: eqPair t :: E) := by
    simpa [term, changeRows, hk, ho, hm, Change.apply, remove] using
      point_cons (point_cons (remove_zero E) (eqPair t)) (eqPair n)
  simp [induced, choices, hk, ho, hd, he, hw]

theorem induced_split (ho : oddFree s) (hq : quaternionic s = false)
    (hu : rows E = k + 1) :
    induced s k E = signedSplit E (finishBD (sig E + eqPair k)) := by
  have hk : ¬rows E ≤ k := by omega
  have hw : multiplicity s k (rows E) = 1 := by
    cases s <;> simp [oddFree, quaternionic] at ho hq <;> simp [multiplicity, orthogonal, hk]
  have hc : choices s k E = ({(1,0),(0,1)} : Finset Signs).filter (· ≤ hd E) := by
    ext a
    simp only [choices, ite_eq_right hk, ite_eq_left ho, mem_splits, hq, Bool.false_eq_true,
      false_implies, and_true, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    apply and_congr_left
    intro _
    simp only [Prod.ext_iff]
    omega
  have he (a : Signs) : point (term s k E a) = point (a :: (0,0) :: remove E a) := by
    simp [term, changeRows, hk, ho, Change.apply, remove]
  rw [induced, hc, hw, Finset.sum_filter, Finset.sum_pair (by decide)]
  have hp : ((1,0) : Signs) ≤ hd E ↔ 0 < (hd E).1 :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h,Nat.zero_le _⟩⟩
  have hq' : ((0,1) : Signs) ≤ hd E ↔ 0 < (hd E).2 :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.zero_le _,h⟩⟩
  simp only [he, signedSplit, ← hp, ← hq']
  congr 1
  · split
    · rename_i ha
      rw [finishBD_remove ha hu]; rfl
    · rfl
  · split
    · rename_i ha
      rw [finishBD_remove ha hu]; rfl
    · rfl

end
end BMSZ.Orbit.SYD
