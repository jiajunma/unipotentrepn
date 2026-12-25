import CombUnipotent.Orbit.SignedInduction

/-!
# Linear extension of signed induction

The basis is indexed by finitely supported functions (row multiplicities),
so padding a list with zeros gives literally the same basis vector.
-/

namespace BMSZ.Orbit.SYD
open BMSZ.Analysis (Kind)

variable {s : Kind} {k : ℕ} {E F : SYD} {a b : Signs}

/-- Row functions with finite support, presented by lists. -/
abbrev Point := Set.range value

def point (E : SYD) : Point := ⟨value E,E,rfl⟩

theorem point_eq : point E = point F ↔ ∀ i, value E i = value F i :=
  Subtype.ext_iff.trans funext_iff

theorem point_tail (h : point E = point F) : point E.tail = point F.tail := by
  apply point_eq.mpr
  intro i
  simpa only [value_succ] using point_eq.mp h (i + 1)

theorem point_head (h : point E = point F) : hd E = hd F := point_eq.mp h 0

theorem point_cons (h : point E = point F) (a : Signs) :
    point (a :: E) = point (a :: F) := by
  apply point_eq.mpr
  rintro (_|i)
  · rfl
  · exact point_eq.mp h i

theorem rows_congr (h : point E = point F) : rows E = rows F := by
  induction E generalizing F with
  | nil =>
    induction F with
    | nil => rfl
    | cons a F ih =>
      have ha : (0,0) = a := point_head h
      subst a
      exact (ih (point_tail h)).trans (by simp [rows])
  | cons a E ih =>
    rw [rows_split F, ← point_head h, ← ih (point_tail h)]
    rfl

theorem term_congr (h : point E = point F) (s : Kind) (k : ℕ) (a : Signs) :
    point (term s k E a) = point (term s k F a) := by
  unfold term Change.apply
  rw [rows_congr h, point_head h]
  exact point_cons (point_cons (point_cons (point_tail h) _) _) _

theorem term_point_injective (s : Kind) (k : ℕ) (E : SYD) :
    Function.Injective (fun c ↦ point (term s k E c)) :=
  fun _ _ he ↦ term_injective s k E (congrArg Subtype.val he)

/-- Different inducing diagrams with the same number of rows have
disjoint outputs. The deleted part of the first row group is recoverable. -/
theorem Permitted.recover (hE : Permitted s k E) (hF : Permitted s k F)
    (hu : rows E = rows F) (ha : a ∈ choices s k E) (hb : b ∈ choices s k F)
    (he : point (term s k E a) = point (term s k F b)) :
    a = b ∧ point E = point F := by
  have hc := point_eq.mp he (if rows E ≤ k then 1 else 0)
  rw [term_value, hu, term_value] at hc
  subst b
  have he' := point_tail (point_tail he)
  have ht : point E.tail = point F.tail := by
    simpa only [term, Change.apply, List.tail_cons] using point_tail he'
  have h₀ : hd E - (changeRows s k (rows E) a).r =
      hd F - (changeRows s k (rows F) a).r := point_head he'
  have h₁ := (hE.correct ha).bound
  have h₂ := (hF.correct hb).bound
  rw [hu] at h₀ h₁
  have hh : hd E = hd F := by
    obtain ⟨hx,hy⟩ := h₁
    obtain ⟨hx',hy'⟩ := h₂
    rw [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub] at h₀
    rw [Prod.ext_iff]
    omega
  refine ⟨rfl,point_eq.mpr ?_⟩
  rintro (_|i)
  · exact hh
  · rw [value_succ, value_succ]; exact point_eq.mp ht _

noncomputable section

abbrev Cycle := Point →₀ ℤ

def basis (E : SYD) : Cycle := Finsupp.single (point E) 1

def induced (s : Kind) (k : ℕ) (E : SYD) : Cycle :=
  ∑ c ∈ choices s k E, Finsupp.single (point (term s k E c)) (multiplicity s k (rows E) : ℤ)

theorem induced_congr (h : point E = point F) (s : Kind) (k : ℕ) :
    induced s k E = induced s k F := by
  have he : choices s k E = choices s k F := by
    unfold choices
    rw [rows_congr h, point_head h]
  unfold induced
  rw [he, rows_congr h]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [term_congr h]

/-- The map in §9.6 on integral cycles. -/
def inductionMap (s : Kind) (k : ℕ) : Cycle →ₗ[ℤ] Cycle :=
  Finsupp.linearCombination ℤ fun v : Point ↦ induced s k (Classical.choose v.property)

theorem inductionMap_basis (s : Kind) (k : ℕ) (E : SYD) :
    inductionMap s k (basis E) = induced s k E := by
  rw [inductionMap, basis, Finsupp.linearCombination_single, one_smul]
  exact induced_congr (Subtype.ext (Classical.choose_spec (point E).property)) _ _

theorem coefficient (ha : a ∈ choices s k E) :
    induced s k E (point (term s k E a)) = multiplicity s k (rows E) := by
  classical
  rw [induced, sum_apply, Finset.sum_eq_single_of_mem a ha]
  · exact Finsupp.single_eq_same
  · intro b _ hb
    exact Finsupp.single_eq_of_ne fun he ↦ hb ((term_point_injective s k E he).symm)

theorem multiplicity_pos (s : Kind) (k u : ℕ) : 0 < multiplicity s k u := by
  unfold multiplicity
  split_ifs <;> omega

theorem mem_support {v : Point} :
    v ∈ (induced s k E).support ↔ ∃ c ∈ choices s k E, point (term s k E c) = v := by
  classical
  rw [Finsupp.mem_support_iff]
  constructor
  · intro hn
    by_contra! he
    apply hn
    rw [induced, sum_apply]
    exact Finset.sum_eq_zero fun c hc ↦ Finsupp.single_eq_of_ne (Ne.symm (he c hc))
  · rintro ⟨c,hc,rfl⟩
    rw [coefficient hc]
    exact_mod_cast (multiplicity_pos _ _ _).ne'

theorem support_card (s : Kind) (k : ℕ) (E : SYD) :
    (induced s k E).support.card = (choices s k E).card := by
  classical
  have he : (induced s k E).support = (choices s k E).image fun c ↦ point (term s k E c) := by
    ext v; exact mem_support.trans Finset.mem_image.symm
  rw [he, Finset.card_image_of_injective _ (term_point_injective s k E)]

theorem Permitted.induced_ne_zero (h : Permitted s k E) : induced s k E ≠ 0 := by
  obtain ⟨a,ha⟩ := h.nonempty
  have ht := mem_support.mpr ⟨a,ha,rfl⟩
  intro he
  simp [he] at ht

/-- Every term in the linear extension has the target type, signature and
complex orbit. The index is exactly 1 or 2 as specified in Appendix A. -/
theorem Permitted.induction_spec (h : Permitted s k E) {v : Point}
    (hv : v ∈ (inductionMap s k (basis E)).support) :
    ∃ F : SYD, point F = v ∧ Typed s F ∧ sig F = sig E + eqPair k ∧
      cols F = induceComplex s k (cols E) ∧
      inductionMap s k (basis E) v = multiplicity s k (rows E) := by
  rw [inductionMap_basis] at hv ⊢
  obtain ⟨a,ha,rfl⟩ := mem_support.mp hv
  obtain ⟨ht,hs,hc⟩ := h.term_spec ha
  exact ⟨_,rfl,ht,hs,hc,coefficient ha⟩

/-- A cycle on signed diagrams over one complex orbit and one signature. -/
def Over (s : Kind) (xs : DualPart) (p : Signs) (m : Cycle) : Prop :=
  ∀ v ∈ m.support, ∃ E : SYD, point E = v ∧ Typed s E ∧ sig E = p ∧ cols E = xs

variable {m : Cycle} {xs : DualPart} {p : Signs}

theorem Over.at_point (h : Over s xs p m) (hp : 0 < k) (hk : second xs ≤ k)
    (hq : quaternionic s → k % 2 = 0) {v : Point} (hv : v ∈ m.support) :
    ∃ E : SYD, point E = v ∧ Permitted s k E ∧ sig E = p ∧ cols E = xs := by
  obtain ⟨E,he,ht,hs,hc⟩ := h v hv
  exact ⟨E,he,⟨ht,hp,by rwa [← second_cols,hc],hq⟩,hs,hc⟩

theorem map_expansion (s : Kind) (k : ℕ) (m : Cycle) (w : Point) :
    inductionMap s k m w =
      ∑ v ∈ m.support, m v * inductionMap s k (Finsupp.single v 1) w := by
  unfold inductionMap
  simp only [Finsupp.linearCombination_single, one_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_apply]
  simp only [smul_apply, smul_eq_mul]

theorem Over.induce (h : Over s xs p m) (hp : 0 < k) (hk : second xs ≤ k)
    (hq : quaternionic s → k % 2 = 0) :
    Over s (induceComplex s k xs) (p + eqPair k) (inductionMap s k m) := by
  intro w hw
  rw [Finsupp.mem_support_iff, map_expansion] at hw
  obtain ⟨v,hv,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨E,rfl,he,rfl,rfl⟩ := h.at_point hp hk hq hv
  have ht : w ∈ (inductionMap s k (basis E)).support :=
    Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hn)
  obtain ⟨F,he',ht',hs,hc,_⟩ := he.induction_spec ht
  exact ⟨F,he',ht',hs,hc⟩

/-- No cancellation is possible among the outputs from distinct inputs
in a fixed fibre, even when the coefficients have either sign. -/
theorem Over.coefficient (h : Over s (cols E) p m) (he : Permitted s k E)
    (ha : a ∈ choices s k E) :
    inductionMap s k m (point (term s k E a)) = m (point E) * multiplicity s k (rows E) := by
  classical
  rw [map_expansion, Finset.sum_eq_single (point E)]
  · rw [← show basis E = Finsupp.single (point E) 1 from rfl,
      inductionMap_basis, SYD.coefficient ha]
  · intro v hv hn
    have hk : second (cols E) ≤ k := by simpa using he.range
    obtain ⟨F,rfl,hf,_,hc⟩ := h.at_point he.positive hk he.even hv
    have ho : rows F = rows E := by rw [← first_cols, hc, first_cols]
    have hz : point (term s k E a) ∉ (induced s k F).support := by
      intro hm
      obtain ⟨b,hb,hb'⟩ := mem_support.mp hm
      exact hn (hf.recover he ho hb ha hb').2
    rw [← show basis F = Finsupp.single (point F) 1 from rfl, inductionMap_basis,
      Finsupp.notMem_support_iff.mp hz, mul_zero]
  · intro hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]

theorem Over.induce_ne_zero (h : Over s xs p m) (hp : 0 < k) (hk : second xs ≤ k)
    (hq : quaternionic s → k % 2 = 0) (hm : m ≠ 0) : inductionMap s k m ≠ 0 := by
  obtain ⟨v,hv⟩ := Finsupp.support_nonempty_iff.mpr hm
  obtain ⟨E,rfl,he,_,rfl⟩ := h.at_point hp hk hq hv
  obtain ⟨a,ha⟩ := he.nonempty
  have hn := mul_ne_zero (Finsupp.mem_support_iff.mp hv)
    (show (multiplicity s k (rows E) : ℤ) ≠ 0 by exact_mod_cast (multiplicity_pos s k _).ne')
  rw [← h.coefficient he ha] at hn
  intro hh
  exact hn (by rw [hh]; rfl)

end

end BMSZ.Orbit.SYD
