import CombUnipotent.Analysis.ActualMarginsSplit

/-!
# The actual signatures on pp. 45–47 and 70

The residual and total split signatures are of type D when the source
has type B. In the quaternionic case κ is even. The k−2 signatures
of the last term in Lemma 7.9(d) have different convergence margins.
-/

noncomputable section
namespace BMSZ.Analysis.ActualMargins
open RootDensity

variable {s a b : Signature} {κ : ℕ}

def ambientKind (a : Signature) := if a.kind = .B then Kind.D else a.kind

theorem kappa_relation (hd : 2 ≤ s.dim) :
    s.kind.p₀ s.dim a.dim = (κ : ℝ) ↔ a.dim + κ = half s := by
  have ht : 1 ≤ s.dim := by omega
  have hh : s.kind.doubled s.dim = 2 * (half s : ℝ) := by
    unfold half
    cases s.kind <;> simp [Kind.doubled,Nat.cast_sub ht]
  rw [← Kind.kappa_eq,hh]
  constructor
  · intro h
    exact_mod_cast (show (a.dim : ℝ) + κ = half s by linarith)
  · intro h
    have : (a.dim : ℝ) + κ = half s := by exact_mod_cast h
    linarith

theorem residual_even (ha : a.kind = s.kind.dual) (hk : a.dim + κ = half s)
    (hs : s.kind = .Cstar ∨ s.kind = .Dstar) : κ % 2 = 0 := by
  have hu := dim_parity a
  have hv := dim_parity s
  rw [ha] at hu
  rcases hs with hs|hs <;> simp [half,hs,Kind.dual] at hu hv hk <;> omega

/-- From (10.1) to the three signatures displayed immediately afterwards. -/
theorem signatures_10_2 (hd : 2 ≤ s.dim) (ha : a.kind = s.kind.dual)
    (hk : s.kind.p₀ s.dim a.dim = (κ : ℝ)) :
    ∃ b o r : Signature, Split s a b κ ∧
      o.kind = ambientKind a ∧ o.p = a.dim + κ ∧ o.q = o.p ∧
      r.kind = ambientKind a ∧ r.p = κ ∧ r.q = r.p := by
  have hsize := (kappa_relation hd).mp hk
  have he (h : a.kind = .Cstar) : κ % 2 = 0 := by
    apply residual_even ha hsize
    rw [ha] at h
    cases e : s.kind <;> simp [e,Kind.dual] at h ⊢
  have ht : Valid a.kind (a.p + κ) (a.q + κ) := by
    have hv := a.valid
    cases e : a.kind <;> rw [e] at hv <;> simp [Valid] at hv ⊢ <;>
      first | omega | have := he e; omega
  have hs (m : ℕ) (hm : a.kind = .Cstar → m % 2 = 0) : Valid (ambientKind a) m m := by
    unfold ambientKind
    cases e : a.kind <;> simp [e,Valid] at hm ⊢ <;> omega
  have hm : Valid (ambientKind a) (a.dim + κ) (a.dim + κ) := by
    apply hs
    intro h
    have := dim_parity a
    simp [h] at this
    have := he h
    omega
  exact ⟨⟨a.kind,a.p+κ,a.q+κ,ht⟩,⟨ambientKind a,a.dim+κ,a.dim+κ,hm⟩,
    ⟨ambientKind a,κ,κ,hs κ he⟩,⟨hd,ha,ha,rfl,rfl,hsize⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable (h : Split s a b κ)
include h

/-- Under (7.21) the absolute character parameter is zero or has
absolute value one half. This is the input from character theory. -/
theorem Split.principal_series (χ μ : ℝ) (hχ : 2*|χ| = s.kind.mult - 1) :
    2*|χ| - (2*(κ : ℝ))/2 - (ambientKind a).mult < μ ↔ -(κ : ℝ) - 1 < μ := by
  have he : (ambientKind a).mult = s.kind.mult := by
    simp only [ambientKind,h.src]
    cases s.kind <;> simp [Kind.dual,Kind.mult]
  rw [he,hχ]
  constructor <;> intro h' <;> linarith

/-- The k−2 index set for C* is nonempty even at the lower endpoint. -/
theorem Split.smaller_exists (hs : s.kind = .Cstar) :
    ∃ t : Signature, t.kind = .Cstar ∧ t.dim + 2 = s.dim := by
  have he := dim_parity s
  simp [hs] at he
  have := h.size
  exact ⟨⟨.Cstar,s.dim-2,0,by simp [Valid]; omega⟩,rfl,by change s.dim - 2 + 0 + 2 = s.dim; omega⟩

/-- The quotient term of (7.12d) is written using full coinvariants.
The stronger estimates below do not identify that term with an integral quotient. -/
theorem Split.smaller (hs : s.kind = .Cstar) (t : Signature)
    (ht : t.kind = .Cstar) (hdim : t.dim + 2 = s.dim)
    {μ : ℝ} (hp : -(κ : ℝ) - 1 < μ) :
    first t a μ = first s a μ - 2 ∧ second t a b = 6 ∧
    0 < first t a μ ∧ t.kind.delta < first t a μ + second t a b ∧
    t.kind.nu t.dim + t.kind.extra - b.dim < exponent t a μ := by
  have hd : (t.dim : ℝ) + 2 = s.dim := by exact_mod_cast hdim
  have hD : first t a μ = first s a μ - 2 := by unfold first; linarith
  have hE : second t a b = 6 := by
    rw [second,h.total,hs,ht]
    simp only [Kind.doubled,Kind.nu]
    linarith
  have hpos : 0 < first t a μ := by rw [hD,h.first_gap,hs]; norm_num; linarith
  refine ⟨hD,hE,hpos,?_,?_⟩
  · rw [hE,ht]
    norm_num [Kind.delta,Kind.mult]
    linarith
  · apply (second_margin a.dim b.dim (t.kind.nu t.dim)
      (first t a μ) t.kind.delta t.kind.extra).2.mpr
    rw [← second,hE,ht,← lt_sub_iff_add_lt]
    norm_num [Kind.delta,Kind.mult,Kind.extra,loss,max_lt_iff]
    linarith

end BMSZ.Analysis.ActualMargins
