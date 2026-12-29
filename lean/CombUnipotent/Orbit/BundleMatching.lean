import CombUnipotent.Orbit.Matching

/-!
# Proposition 10.5 with unrestricted fibre ranks

The two ranks of a complementary sign need not be 0 or 1. Sum over
the real forms with one nonnegative integer for each allowed cut.
No marking of the source diagram and no decomposition into lines is used.
-/

noncomputable section
namespace BMSZ.Orbit.SYD.Bundle
open BMSZ.Analysis (Kind)

variable {s : Kind} {xs : DualPart} {E : SYD} {r : ℕ}

/-- Separate multiplicities for the two possible deletions. -/
def cut (E : SYD) (w : Signs → ℕ) (f : SYD → Cycle) : Cycle :=
  (if 0 < (hd E).1 then (w (1,0) : ℤ) • f ((0,0) :: remove E (1,0)) else 0) +
  (if 0 < (hd E).2 then (w (0,1) : ℤ) • f ((0,0) :: remove E (0,1)) else 0)

def Full (E : SYD) (r : ℕ) (w : Signs → ℕ) : Prop :=
  ∀ e : Signs, e.1 + e.2 = 1 → e ≤ hd E → w e = r

theorem cut_add (E : SYD) (v w : Signs → ℕ) (f : SYD → Cycle) :
    cut E v f + cut E w f = cut E (v + w) f := by
  rw [cut, cut, cut, add_add_add_comm]
  simp only [Pi.add_apply, Nat.cast_add, add_smul]
  split_ifs <;> simp

theorem cut_full {w : Signs → ℕ} (hw : Full E r w) (f : SYD → Cycle) :
    cut E w f = (r : ℤ) • signedSplit E f := by
  rw [cut, signedSplit, smul_add]
  congr 1
  · split
    next h => rw [hw (1,0) rfl ⟨h,Nat.zero_le _⟩]
    next => rw [smul_zero]
  · split
    next h => rw [hw (0,1) rfl ⟨Nat.zero_le _,h⟩]
    next => rw [smul_zero]

/-- The second cut is available only in the newly inserted rows. -/
def bd (E : SYD) (p : Signs) (w : Signs → ℕ) : Cycle :=
  if base E ≤ p then cut ((p - base E) :: E) w basis else 0

def BDData (s : Kind) (xs : DualPart) (E : SYD) (r : ℕ) (w : Signs → Signs → ℕ) : Prop :=
  ∀ p ∈ signatures s xs.sum, base E ≤ p → Full ((p - base E) :: E) r (w p)

theorem orthogonal_sum (ho : s = .B ∨ s = .D) (h : Situation s xs E)
    {w : Signs → Signs → ℕ} (hw : BDData s xs E r w) :
    let k := kappa s xs.sum (cols E).sum
    ∑ p ∈ signatures s xs.sum, bd E p (w p) =
      (r : ℤ) • (2 : ℤ) • induced s.dual k E := by
  intro k
  have hq : quaternionic s = false := by rcases ho with rfl|rfl <;> rfl
  have hf : orthogonal s := by rcases ho with rfl|rfl <;> rfl
  have ht : oddFree s.dual = false := by rcases ho with rfl|rfl <;> rfl
  have hs := h.good.ortho (by simp [hq]) hf
  obtain ⟨hu,hn⟩ := h.naive (Or.inl hf)
  have hk : k = first xs - 1 := by simp [k, h.good.kappa_eq, hf, hq]
  have hle : rows E ≤ k := by omega
  have hb := base_total E
  have hh : xs.sum = (base E).1 + (base E).2 + (k - rows E + 1) := by omega
  rw [induced_free ht hle (by simp [hq]), signatures_dual, ← sum_signedSplit _ hq,
    Finset.smul_sum]
  apply translate_sum s (base E) hh (by simp [hq])
  · intro p hp
    rw [bd, ite_eq_right hp]
  · intro a ha
    have hm := (mem_ordinary hq).mp ha
    have hp : base E + a ∈ signatures s xs.sum := by
      apply (mem_ordinary hq).mpr
      simp only [Prod.fst_add, Prod.snd_add]
      omega
    have hw' := hw _ hp (le_add _ _)
    rw [add_sub] at hw'
    rw [bd, ite_eq_left (le_add _ _), add_sub, cut_full hw']

/-- With symplectic or metaplectic intermediate group both steps are
naive in the first case. The boundary case takes coinvariants first. -/
def cm (xs : DualPart) (E : SYD) (r : ℕ) (q : Signs) (w : Signs → ℕ) : Cycle :=
  if (cols E).sum = xs.tail.sum then
    (r : ℤ) • finishBD q (eqPair ((first xs - second xs)/2) :: E)
  else cut E w (finishBD q)

def CMData (xs : DualPart) (E : SYD) (r : ℕ) (v w : Signs → ℕ) : Prop :=
  (cols E).sum ≠ xs.tail.sum → Full E r (v + w)

theorem symplectic_pair (ho : s = .C ∨ s = .M) (h : Situation s xs E)
    {v w : Signs → ℕ} (hw : CMData xs E r v w) :
    let k := kappa s xs.sum (cols E).sum
    let q := sig E + eqPair k
    cm xs E r q v + cm xs E r q w = (r : ℤ) • induced s.dual k E := by
  intro k q
  have hq : quaternionic s.dual = false := by rcases ho with rfl|rfl <;> rfl
  have hf : orthogonal s = false := by rcases ho with rfl|rfl <;> rfl
  have ht : oddFree s.dual := by rcases ho with rfl|rfl <;> rfl
  have h₀ : quaternionic s = false := by simpa using hq
  have he := h.parity hf
  have hi := h.good.le
  have h₁ := h.good.extra
  have hu := h.rows_eq
  have hl := second_le_first h.part.sorted
  have hk : k = first xs + 1 - ((cols E).sum - xs.tail.sum) := by
    simp [k, h.good.kappa_eq, hf, h₀]
  by_cases hn : (cols E).sum = xs.tail.sum
  · let j := (first xs - second xs)/2
    have hh : k = rows E + 2*j + 1 := by unfold j; omega
    have hz : base (eqPair j :: E) + eqPair 1 = q := by
      rw [base_cons]
      unfold q
      ext <;> simp [eqPair] <;> omega
    rw [cm, cm, ite_eq_left hn, ite_eq_left hn, finishBD_add hz,
      induced_fixed ht hh (by decide) (by simp [hq]), ← smul_add]
    rw [basis, ← Finsupp.single_add]
    rfl
  · have hx := h.good.balanced hn
    have hb : rows E = k+1 := by omega
    rw [cm, cm, ite_eq_right hn, ite_eq_right hn, cut_add, cut_full (hw hn),
      induced_split ht hq hb]

/-- The extra columns are read only on the applicable branch. -/
structure Ranks where
  source : ℕ
  firstCut : Signs → ℕ
  twisted : Signs → ℕ
  secondCut : Signs → Signs → ℕ

def Ranks.Valid (R : Ranks) (s : Kind) (xs : DualPart) (E : SYD) : Prop :=
  match s with
  | .B | .D => BDData s xs E R.source R.secondCut
  | .C | .M => CMData xs E R.source R.firstCut R.twisted
  | .Cstar | .Dstar => True

def Ranks.lift (R : Ranks) (s : Kind) (xs : DualPart) (E : SYD) (k : ℕ) : Cycle :=
  let q := sig E + eqPair k
  match s with
  | .B | .D => ∑ p ∈ signatures s xs.sum, bd E p (R.secondCut p)
  | .C | .M => cm xs E R.source q R.firstCut + cm xs E R.source q R.twisted
  | .Dstar => (R.source : ℤ) • twiceNaive .Dstar E (eqPair (xs.sum/2)) q
  | .Cstar => (R.source : ℤ) • ∑ p ∈ signatures s xs.sum, twiceNaive .Cstar E p q

theorem term (h : Situation s xs E) (hn : quaternionic s → xs.sum % 2 = 0)
    {R : Ranks} (hr : R.Valid s xs E) :
    let k := kappa s xs.sum (cols E).sum
    R.lift s xs E k = (R.source : ℤ) • doubleFactor s • induced s.dual k E := by
  cases s with
  | B => exact orthogonal_sum (Or.inl rfl) h hr
  | D => exact orthogonal_sum (Or.inr rfl) h hr
  | C =>
    simp only [show doubleFactor .C = 1 from rfl, one_smul]
    exact symplectic_pair (Or.inl rfl) h hr
  | M =>
    simp only [show doubleFactor .M = 1 from rfl, one_smul]
    exact symplectic_pair (Or.inr rfl) h hr
  | Cstar =>
    simp only [show doubleFactor .Cstar = 1 from rfl, one_smul]
    exact congrArg (fun z ↦ (R.source : ℤ) • z) (prop_10_5_d h (hn rfl))
  | Dstar =>
    simp only [show doubleFactor .Dstar = 1 from rfl, one_smul]
    exact congrArg (fun z ↦ (R.source : ℤ) • z) (prop_10_5_c h (hn rfl))

/-- Integer sums, allowing several bundles over a single orbit, including
virtual differences. This is a statement about weak cycles only. -/
theorem prop_10_5 {ι : Type*} (A : Finset ι) (c : ι → ℤ) (D : ι → SYD)
    (R : ι → Ranks) {n : ℕ} (hn : quaternionic s → xs.sum % 2 = 0)
    (h : ∀ i ∈ A, Situation s xs (D i) ∧ (cols (D i)).sum = n ∧ (R i).Valid s xs (D i)) :
    let k := kappa s xs.sum n
    ∑ i ∈ A, c i • (R i).lift s xs (D i) k =
      doubleFactor s • inductionMap s.dual k
        (∑ i ∈ A, c i • ((R i).source : ℤ) • basis (D i)) := by
  intro k
  simp only [map_sum, map_smul, inductionMap_basis, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hs,he,hr⟩ := h i hi
  unfold k
  rw [← he, term hs hn hr, smul_comm (doubleFactor s) (c i),
    smul_comm (doubleFactor s) ((R i).source : ℤ)]

end BMSZ.Orbit.SYD.Bundle
