import CombUnipotent.Theory.JAMSAdjointModel

/-! # A test for the central component of an element -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace

variable {L U : Type} [Ring U] [Algebra ℂ U]
  {g : L → U} {starL : L → L} {χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ}

/-- The element has a lift to a finite model on which all fixed vectors
map into the kernel of the central character. -/
def ZeroComponent (g : L → U) (starL : L → L)
    (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ) (u : U) : Prop :=
  ∃ P : Model g starL, (∃ v : P.V, P.q v = u) ∧
    ∀ w : P.V, (∀ x, P.d x w = 0) →
      ∃ z : Subalgebra.center ℂ U, z.val = P.q w ∧ χ z = 0

theorem zero_component_zero : ZeroComponent g starL χ 0 := by
  let P : Model g starL := { scalarModel g starL with
    q := 0
    equiv := by intros; simp }
  exact ⟨P, ⟨0, rfl⟩, fun w _ ↦ ⟨0, rfl, map_zero χ⟩⟩

theorem zero_component_add {a b : U} (ha : ZeroComponent g starL χ a)
    (hb : ZeroComponent g starL χ b) : ZeroComponent g starL χ (a + b) := by
  obtain ⟨P, ⟨v, rfl⟩, hp⟩ := ha
  obtain ⟨Q, ⟨w, rfl⟩, hq⟩ := hb
  refine ⟨sumModel P Q, ⟨WithLp.toLp 2 (v, w), rfl⟩, ?_⟩
  intro u hu
  obtain ⟨x, hx, hχ⟩ := hp u.ofLp.1
    (fun i ↦ congrArg (fun t : WithLp 2 (P.V × Q.V) ↦ t.ofLp.1) (hu i))
  obtain ⟨y, hy, hψ⟩ := hq u.ofLp.2
    (fun i ↦ congrArg (fun t : WithLp 2 (P.V × Q.V) ↦ t.ofLp.2) (hu i))
  refine ⟨x + y, ?_, by rw [map_add, hχ, hψ, add_zero]⟩
  exact congrArg₂ (· + ·) hx hy

theorem zero_component_neg {a : U} (ha : ZeroComponent g starL χ a) :
    ZeroComponent g starL χ (-a) := by
  obtain ⟨P, ⟨v, rfl⟩, hp⟩ := ha
  exact ⟨P, ⟨-v, map_neg P.q v⟩, hp⟩

/-- The invariant lift of the unit prevents the test from vanishing on it. -/
theorem not_zero_component_one : ¬ ZeroComponent g starL χ 1 := by
  rintro ⟨P, ⟨v, hv⟩, hp⟩
  obtain ⟨w, hw, hfix⟩ := fixed_lift P v (by rw [hv]; exact Subalgebra.one_mem _)
  obtain ⟨z, hz, hχ⟩ := hp w hfix
  have ho : z = 1 := Subtype.ext (hz.trans (hw.trans hv))
  rw [ho, map_one] at hχ
  exact one_ne_zero hχ

/-- The largest two-sided ideal on which this test vanishes. -/
def centralIdeal (g : L → U) (starL : L → L) (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ) :
    TwoSidedIdeal U :=
  TwoSidedIdeal.mk' {u : U | ∀ a b, ZeroComponent g starL χ (a * u * b)}
    (by intro a b; rw [mul_zero, zero_mul]; exact zero_component_zero)
    (by
      intro x y hx hy a b
      rw [mul_add, add_mul]
      exact zero_component_add (hx a b) (hy a b))
    (by
      intro x hx a b
      rw [mul_neg, neg_mul]
      exact zero_component_neg (hx a b))
    (by
      intro x y hy a b
      rw [← mul_assoc a x y]
      exact hy (a * x) b)
    (by
      intro x y hx a b
      rw [← mul_assoc a x y, mul_assoc (a * x)]
      exact hx a (y * b))

theorem mem_centralIdeal (u : U) :
    u ∈ centralIdeal g starL χ ↔ ∀ a b, ZeroComponent g starL χ (a * u * b) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem centralIdeal_proper : centralIdeal g starL χ ≠ ⊤ := by
  intro h
  have hm := (centralIdeal g starL χ).one_mem_iff.mpr h
  rw [mem_centralIdeal] at hm
  exact (not_zero_component_one (g := g) (starL := starL) (χ := χ))
    (by simpa only [mul_one] using hm 1 1)

end BMSZ.Theory.Paper.JAMS.AdjointSpace
