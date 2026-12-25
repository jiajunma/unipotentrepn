import CombUnipotent.Orbit.SignatureSum

/-!
# The combinatorial identities of Proposition 10.5

The source is a single marked diagram X of the descended orbit, with
E = X.unmark. The left side is the weak cycle of the two actual lifts.
The right side is the induction map of §9.6. The results require no
positivity or nonvanishing assumption on either lift.
-/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)

variable {s : Kind} {γ : RootType} {xs : DualPart} {E : SYD} {X : ILS} {k n : ℕ}

/-- Hypotheses in §10.1 on a diagram over the descended orbit.
Comparisons use column numbers, allowing zero padding on either side. -/
structure Situation (s : Kind) (xs : DualPart) (E : SYD) : Prop where
  part : Partition (orthogonal s) xs
  typed : Typed s.dual E
  good : Good s xs (cols E).sum
  shape : ∀ i, (cols E).getD i 0 =
    (DualPart.momentDescent xs (cols E).sum).getD i 0

theorem Situation.rows_eq (h : Situation s xs E) :
    rows E = second xs + ((cols E).sum - xs.tail.sum) := by
  have he : first (cols E) = first (DualPart.momentDescent xs (cols E).sum) := h.shape 0
  rw [first_cols, DualPart.momentDescent, first_addFirst, first_tail] at he
  exact he

theorem Situation.kappa_ge (h : Situation s xs E) :
    rows E.tail ≤ kappa s xs.sum (cols E).sum := by
  have he : second (cols E) = second (DualPart.momentDescent xs (cols E).sum) := h.shape 1
  rw [← second_cols, he]
  exact h.good.kappa_ge h.part.sorted

theorem Situation.permitted (h : Situation s xs E) (hn : 2 ≤ xs.sum)
    (hq : quaternionic s → xs.sum % 2 = 0) :
    Permitted s.dual (kappa s xs.sum (cols E).sum) E := by
  refine ⟨h.typed,h.good.kappa_pos h.part.sorted hn,h.kappa_ge,?_⟩
  rw [quaternionic_dual]
  intro he
  apply kappa_even he (hq he)
  have hp := h.typed.signature
  rw [← sig_total]
  cases s <;> simp [RowOK, Kind.dual, oddFree, quaternionic, bothEven] at he hp <;> omega

theorem Situation.naive (h : Situation s xs E) (ho : orthogonal s ∨ quaternionic s) :
    rows E = second xs ∧ xs.sum = (cols E).sum + first xs := by
  rw [h.rows_eq, h.good.naive ho, sum_split xs]
  omega

theorem Situation.parity (h : Situation s xs E) (ho : orthogonal s = false) :
    first xs % 2 = second xs % 2 := by
  have he := h.part.parity
  rw [ho] at he
  exact first_pair he

theorem signatures_dual (s : Kind) (n : ℕ) : signatures s.dual n = signatures s n := by
  ext a; simp

@[simp] theorem ordinary_real (γ : RootType) : quaternionic (ordinary γ) = false := by
  cases γ <;> rfl

theorem ordinary_orthogonal (γ : RootType) : orthogonal (ordinary γ) = oddFree (ordinary γ) := by
  cases γ <;> rfl

noncomputable section

/-- Proposition 10.5(a). Sum over all signatures of the intermediate
orthogonal group. Each split direction contributes one copy. -/
theorem prop_10_5_a (ho : oddFree (ordinary γ))
    (h : Situation (ordinary γ) xs X.unmark) :
    let E := X.unmark
    let k := kappa (ordinary γ) xs.sum (cols E).sum
    (∑ p ∈ signatures (ordinary γ) xs.sum, twice X γ p (sig E + eqPair k)) =
      (2 : ℤ) • induced (ordinary γ).dual k E := by
  intro E k
  have hq := ordinary_real γ
  have hf : orthogonal (ordinary γ) := by rw [ordinary_orthogonal, ho]
  have h₀ : ¬quaternionic (ordinary γ) := by simp
  have hs := h.good.ortho h₀ hf
  obtain ⟨hu,hn⟩ := h.naive (Or.inl hf)
  have hk : k = first xs - 1 := by simp [k, E, h.good.kappa_eq, hf]
  have hle : rows E ≤ k := by unfold E; omega
  have ht := h.typed.balanced (by simp [ho])
  have hb := base_total E
  have hh : xs.sum = (base E).1 + (base E).2 + (k - rows E + 1) := by
    unfold E at *
    omega
  rw [induced_free (by simp [ho]) hle (by simp), signatures_dual,
    ← sum_signedSplit _ hq]
  apply translate_sum _ _ hh (by simp)
  · intro p hp; exact twice_bd_eq_zero ho hp _
  · intro a ha
    have he := (mem_ordinary hq).mp ha
    have ht' : sig E + eqPair k = eqPair ((sig E).1 + k) := by
      rw [eqPair_add, show sig E = eqPair (sig E).1 from Prod.ext rfl ht.symm]
      rfl
    rw [ht']
    apply twice_bd ho rfl
    ext <;> simp [eqPair] <;> unfold E at * <;> omega

/-- The naive case in part (b), including a pair of equal initial columns. -/
theorem twice_cm_fixed (ho : oddFree (ordinary γ) = false)
    (he : base X.unmark + eqPair n = eqPair k) :
    let E := X.unmark
    let l := rows E + 2 * n + 1
    let q := sig E + eqPair l
    twice X γ (eqPair k) q + twice (X.twistBD (-1) (-1)) γ (eqPair k) q =
      induced (ordinary γ).dual l E := by
  intro E l q
  have hd : base (ILS.unmark (X.twistBD (-1) (-1))) + eqPair n = eqPair k := by
    rwa [unmark_det]
  have hh : base (eqPair n :: E) + eqPair 1 = q := by
    rw [base_cons]
    unfold q l
    ext <;> simp [eqPair] <;> omega
  rw [twice_cm_standard ho he, twice_cm_standard ho hd, unmark_det, finishBD_add hh,
    induced_fixed (t := n) (n := 1) (by simp [ho]) rfl (by decide) (by simp)]
  rw [basis, ← Finsupp.single_add]; rfl

/-- Proposition 10.5(b). The second summand is the determinant twist. -/
theorem prop_10_5_b (ho : oddFree (ordinary γ) = false)
    (h : Situation (ordinary γ) xs X.unmark) :
    let E := X.unmark
    let k := kappa (ordinary γ) xs.sum (cols E).sum
    let q := sig E + eqPair k
    twice X γ (eqPair (xs.sum/2)) q + twice (X.twistBD (-1) (-1)) γ (eqPair (xs.sum/2)) q =
      induced (ordinary γ).dual k E := by
  intro E k q
  have hf : orthogonal (ordinary γ) = false := by rw [ordinary_orthogonal, ho]
  have he := h.parity hf
  have hi := h.good.le
  have h₁ := h.good.extra
  have hu := h.rows_eq
  have ht := h.typed.free_difference (by simp [ho])
  have hb := base_total E
  have hz := sum_split xs
  have hl := second_le_first h.part.sorted
  have hk : k = first xs + 1 - ((cols E).sum - xs.tail.sum) := by
    simp [k, E, h.good.kappa_eq, hf]
  change (base E).1 = (base E).2 at ht
  change rows E = second xs + ((cols E).sum - xs.tail.sum) at hu
  by_cases hn : (cols E).sum = xs.tail.sum
  · let j := (first xs - second xs)/2
    have h₀ : base E + eqPair j = eqPair (xs.sum/2) := by
      ext <;> simp [eqPair, j] <;> omega
    have hh : k = rows E + 2*j + 1 := by unfold j; omega
    unfold q
    rw [hh]
    exact twice_cm_fixed ho h₀
  · have hx := h.good.balanced hn
    have hu' : rows E = k+1 := by unfold E at *; omega
    have h₀ : base E = eqPair (xs.sum/2+1) := by
      ext <;> simp [eqPair] <;> unfold E at * <;> omega
    rw [twice_cm_split ho h₀, induced_split (by simp [ho]) (by simp) hu']

/-- In the quaternionic cases good descent is naive. The lift can only
prepend a pair of the prescribed type, uniquely specified by the signature.
A failed nonnegativity or parity condition gives zero. -/
def viaNaive (s : Kind) (E : SYD) (p : Signs) (f : SYD → Cycle) : Cycle := by
  classical
  exact if base E ≤ p ∧ RowOK s (p - base E) then f ((p - base E) :: E) else 0

theorem naive_add {p a : Signs} (he : base E + a = p) (ht : RowOK s a) (f : SYD → Cycle) :
    viaNaive s E p f = f (a :: E) := by
  simp only [viaNaive, le_of_add he, sub_of_add he, ht, and_self, ite_true]

theorem naive_target {p : Signs} (ht : Typed s.dual E)
    (he : base E ≤ p) (ha : RowOK s (p - base E)) :
    Typed s ((p - base E) :: E) ∧ sig ((p - base E) :: E) = p ∧
      rows ((p - base E) :: E) - rows E = (p - base E).1 + (p - base E).2 := by
  refine ⟨⟨ha,ht⟩,?_,?_⟩
  · rw [sig_cons, add_comm, sub_add he]
  · rw [rows, Nat.add_sub_cancel]

def twiceNaive (s : Kind) (E : SYD) (p q : Signs) : Cycle :=
  viaNaive s E p fun F ↦ viaNaive s.dual F q basis

theorem twice_naive_zero {p : Signs} (hz : ¬base E ≤ p) (s : Kind) (q : Signs) :
    twiceNaive s E p q = 0 := by simp [twiceNaive, viaNaive, hz]

theorem twice_naive {p a : Signs} (he : base E + a = p) (ht : RowOK s a)
    (hk : rows E + a.1 + a.2 = k) :
    twiceNaive s E p (sig E + eqPair k) = basis ((0,0) :: a :: E) := by
  rw [twiceNaive, naive_add he ht]
  apply naive_add _ (ok_zero _)
  rw [base_cons, hk]
  exact add_zero _

theorem Situation.quaternionic_data (h : Situation s xs E) (hq : quaternionic s)
    (hn : xs.sum % 2 = 0) :
    let k := kappa s xs.sum (cols E).sum
    rows E ≤ k ∧ xs.sum = (cols E).sum + k ∧ k % 2 = 0 ∧ rows E % 2 = 0 := by
  obtain ⟨hu,he⟩ := h.naive (Or.inr hq)
  have hr := h.typed.rows_even (by simpa using hq)
  have ht := h.typed.signature
  have hp : (cols E).sum % 2 = 0 := by
    rw [← sig_total]
    cases s <;> simp [RowOK, Kind.dual, oddFree, quaternionic, bothEven] at hq ht <;> omega
  have hh := second_le_first h.part.sorted
  dsimp only
  rw [h.good.kappa_eq, ite_eq_left hq]
  omega

/-- Proposition 10.5(c). There is a single intermediate signature. -/
theorem prop_10_5_c (h : Situation .Dstar xs E) (hn : xs.sum % 2 = 0) :
    let k := kappa .Dstar xs.sum (cols E).sum
    twiceNaive .Dstar E (eqPair (xs.sum/2)) (sig E + eqPair k) =
      induced .Cstar k E := by
  intro k
  obtain ⟨hu,he,hk,hr⟩ := h.quaternionic_data rfl hn
  have hp : (base E).1 = (base E).2 := h.typed.free_difference rfl
  have hb := base_total E
  let j := (k - rows E)/2
  have hj : k = rows E + 2*j + 0 := by unfold j k; omega
  have hd : base E + eqPair j = eqPair (xs.sum/2) := by
    ext <;> simp [eqPair] <;> unfold k at * <;> omega
  have ha : RowOK .Dstar (eqPair j) := rfl
  have hh : rows E + (eqPair j).1 + (eqPair j).2 = k := by simp [eqPair]; omega
  rw [twice_naive hd ha hh, induced_fixed rfl hj (by decide) (by simp)]
  simp [basis, eqPair]

/-- Proposition 10.5(d). Only even intermediate signatures occur. -/
theorem prop_10_5_d (h : Situation .Cstar xs E) (hn : xs.sum % 2 = 0) :
    let k := kappa .Cstar xs.sum (cols E).sum
    (∑ p ∈ signatures .Cstar xs.sum, twiceNaive .Cstar E p (sig E + eqPair k)) =
      induced .Dstar k E := by
  intro k
  obtain ⟨hu,he,hk,hr⟩ := h.quaternionic_data rfl hn
  have hb := base_total E
  have hp : bothEven (base E) := by
    have hh : Typed .Cstar ((0,0) :: E) := ⟨ok_zero _,h.typed⟩
    have ht := hh.signature
    rw [sig_cons, show ((0,0) : Signs) + base E = base E from zero_add _] at ht
    exact ht rfl
  have ht : xs.sum = (base E).1 + (base E).2 + (k - rows E) := by unfold k; omega
  rw [induced_free rfl hu (fun _ ↦ ⟨hk,hr⟩), ← show Kind.Cstar.dual = .Dstar from rfl,
    signatures_dual]
  apply translate_sum _ _ ht (fun _ ↦ hp)
  · intro p hz; exact twice_naive_zero hz _ _
  · intro a ha
    obtain ⟨hs,hq⟩ := mem_signatures.mp ha
    apply twice_naive rfl (show RowOK .Cstar a from hq)
    unfold k at *
    omega

/-- Extend a per-diagram calculation to the integral coefficients used by
the associated-cycle algorithm. -/
def weighted (A : ACResult) (f : ILS → Cycle) : Cycle :=
  (A.map fun z ↦ z.1 • f z.2).sum

theorem weighted_induction (A : ACResult) (f : ILS → Cycle) (s : Kind) (k : ℕ) (c : ℤ)
    (h : ∀ z ∈ A, f z.2 = c • induced s k (ILS.unmark z.2)) :
    weighted A f = c • inductionMap s k (weighted A weak) := by
  induction A with
  | nil => simp [weighted]
  | cons z A ih =>
    have hz := h z List.mem_cons_self
    have ht := ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
    change z.1 • f z.2 + weighted A f =
      c • inductionMap s k (z.1 • weak z.2 + weighted A weak)
    rw [hz, ht, map_add, map_smul, weak, inductionMap_basis, smul_add, smul_comm z.1]

/-- Left side of the four parts of Proposition 10.5 at one basis vector.
The two ordinary B labels use the same lift. -/
def doubleWeak (s : Kind) (N k : ℕ) (X : ILS) : Cycle :=
  let E := X.unmark
  let q := sig E + eqPair k
  let p := eqPair (N/2)
  match s with
  | .B => ∑ t ∈ signatures .B N, twice X .Bplus t q
  | .D => ∑ t ∈ signatures .D N, twice X .D t q
  | .C => twice X .C p q + twice (X.twistBD (-1) (-1)) .C p q
  | .M => twice X .M p q + twice (X.twistBD (-1) (-1)) .M p q
  | .Dstar => twiceNaive .Dstar E p q
  | .Cstar => ∑ t ∈ signatures .Cstar N, twiceNaive .Cstar E t q

def doubleFactor (s : Kind) : ℤ := if s = .B ∨ s = .D then 2 else 1

theorem prop_10_5_term (h : Situation s xs X.unmark)
    (hn : quaternionic s → xs.sum % 2 = 0) :
    let k := kappa s xs.sum (cols X.unmark).sum
    doubleWeak s xs.sum k X = doubleFactor s • induced s.dual k X.unmark := by
  cases s with
  | B => exact prop_10_5_a (γ := .Bplus) rfl h
  | D => exact prop_10_5_a (γ := .D) rfl h
  | C =>
    simp only [show doubleFactor .C = 1 from rfl, one_smul]
    exact prop_10_5_b (γ := .C) rfl h
  | M =>
    simp only [show doubleFactor .M = 1 from rfl, one_smul]
    exact prop_10_5_b (γ := .M) rfl h
  | Dstar =>
    simp only [show doubleFactor .Dstar = 1 from rfl, one_smul]
    exact prop_10_5_c h (hn rfl)
  | Cstar =>
    simp only [show doubleFactor .Cstar = 1 from rfl, one_smul]
    exact prop_10_5_d h (hn rfl)

/-- All four weak-cycle identities. Here n is the common dimension of
the input. Any integral linear combination is allowed. -/
theorem prop_10_5 (A : ACResult) (hn : quaternionic s → xs.sum % 2 = 0)
    (h : ∀ z ∈ A, Situation s xs (ILS.unmark z.2) ∧ (cols (ILS.unmark z.2)).sum = n) :
    let k := kappa s xs.sum n
    weighted A (doubleWeak s xs.sum k) =
      doubleFactor s • inductionMap s.dual k (weighted A weak) := by
  intro k
  apply weighted_induction
  intro z hz
  obtain ⟨hs,he⟩ := h z hz
  unfold k
  rw [← he]
  exact prop_10_5_term hs hn

end
end BMSZ.Orbit.SYD
