import CombUnipotent.MYD.MarkedCycle

/-! # Width and equality in the free abelian group

A non-base descent drops exactly one positive BV column, even when
it adds an extra box at the bottom of the next column.
-/

namespace DualPart
open BMSZ.Orbit

variable {dp : DualPart} {γ δ : RootType} {b : ℕ} {τ σ : PBP} {wp wq : PPSet}

/-- The positive column count at a base is one for B and zero otherwise. -/
theorem base_width (h : OrbitInput dp γ) (he : orbitDim dp γ = oddDimension γ) :
    (bvCols dp γ).length = oddDimension γ := by
  have hp := (bvCols_spec h).positive
  have hs := (bvCols_spec h).dimension.trans he
  have ho : oddDimension γ ≤ 1 := by cases γ <;> decide
  cases hc : bvCols dp γ with
  | nil => rw [hc] at hs; exact hs
  | cons x xs =>
    rw [hc] at hp hs
    have hx := hp x List.mem_cons_self
    cases xs with
    | nil => simp only [List.sum_cons,List.sum_nil] at hs; simp; omega
    | cons y ys =>
      have hy := hp y (by simp)
      simp only [List.sum_cons] at hs
      omega

theorem bv_width_step (h : OrbitInput (b :: dp) γ) (hl : γ.IsLiftFrom δ)
    (hn : orbitDim (b :: dp) γ ≠ oddDimension γ) :
    (bvCols (b :: dp) γ).length = (bvCols dp δ).length + 1 := by
  have hd := bvCols_descent h
  rw [show orbitDescent (b :: dp) γ = dp by cases γ <;> rfl] at hd
  rw [(descent_labels hl).2.1, hd]
  have hp := (bvCols_spec h).positive
  have hs := (bvCols_spec h).dimension
  cases hc : bvCols (b :: dp) γ with
  | nil =>
    rw [hc] at hs
    have ho : oddDimension γ ≤ orbitDim (b :: dp) γ := by
      cases γ <;> simp [oddDimension,orbitDim]
    simp only [List.sum_nil] at hs
    omega
  | cons x xs =>
    cases xs with
    | nil =>
      have he : bvExtra (b :: dp) γ = 0 := by
        by_contra hne
        have hh := bvExtra_balanced h hne
        rw [hc] at hp hh
        have hx := hp x List.mem_cons_self
        exact hx.ne' hh
      simp [he]
    | cons y ys => rfl

theorem cycle_width (h : OrbitInput dp γ) (ht : (τ,wp) ∈ extended dp γ) :
    (τ.cycle wp).Width (bvCols dp γ).length := by
  induction dp generalizing γ τ wp with
  | nil =>
    have he := empty_depth h ht
    rw [τ.cycle_empty _ he,((mem_extended _ _ _ _).mp ht).2.1]
    cases γ <;> simp [ACResult.Width,AC.base,bvCols,bvPairs]
  | cons b dp ih =>
    obtain rfl := ((mem_extended _ _ _ _).mp ht).2.1
    by_cases hn : τ.depth = 0
    · rw [τ.cycle_empty _ hn,base_width h ((depth_iff h ht).mp hn)]
      cases τ.γ <;> simp [ACResult.Width,AC.base,oddDimension]
    have k := τ.isDescent_descended
    have hl : τ.γ.IsLiftFrom τ.descended.γ := k.label.symm ▸ τ.isLiftFrom_nextType
    obtain ⟨hi,hu⟩ := descent_input h ht k
    rw [k.cycle_step hn,bv_width_step h hl (mt (depth_iff h ht).mpr hn)]
    exact (ih hi hu).step (τ.toACStepData wp)

/-- Passage between list comparison and comparison of integral cycles.
The labels may differ, for example B⁺ and B⁻. -/
theorem realize_eq_iff_perm (h : OrbitInput dp γ) (ht : (τ,wp) ∈ extended dp γ)
    (h' : OrbitInput dp δ) (ht' : (σ,wq) ∈ extended dp δ)
    (he : bvCols dp γ = bvCols dp δ) :
    (τ.cycle wp).realize = (σ.cycle wq).realize ↔ (τ.cycle wp).Perm (σ.cycle wq) := by
  have hw := cycle_width h ht
  rw [he] at hw
  exact ACResult.realize_eq_iff_perm (τ.cycle_multiplicity wp).1 (σ.cycle_multiplicity wq).1
    hw (cycle_width h' ht')

/-- Every good-parity input yields a nonzero integral cycle with coefficients
one on its support, after collecting identical marked diagrams. -/
theorem integral_cycle (h : OrbitInput dp γ) (ht : (τ,wp) ∈ extended dp γ) :
    (τ.cycle wp).realize ≠ 0 ∧ ∀ x ∈ (τ.cycle wp).realize.support, (τ.cycle wp).realize x = 1 := by
  obtain ⟨hn,hm⟩ := cycle_nonzero h ht
  exact ⟨(ACResult.realize_ne_zero hm.1).mpr hn,ACResult.realize_one hm⟩

theorem prop_11_8_integral (ho : PBP.IsB γ ∨ γ = .D)
    (hi : OrbitInput dp γ) (hu : (τ,wp) ∈ extended dp γ) :
    (τ.cycle wp).realize ≠ 0 ∧
    ∀ x, τ.HasTail → τ.paperTailSymbol = some x →
      ((τ.cycle wp).truncPlus.realize ≠ 0 ↔ x ≠ .s) ∧
      ((τ.cycle wp).truncMinus.realize ≠ 0 ↔ x = .d) := by
  have hm : (τ.cycle wp).UnitCoeffs := (τ.cycle_multiplicity wp).1
  simp only [ACResult.realize_ne_zero hm,ACResult.realize_ne_zero hm.truncPlus,
    ACResult.realize_ne_zero hm.truncMinus]
  exact prop_11_8 ho hi hu

end DualPart
