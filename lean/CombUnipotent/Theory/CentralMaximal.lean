import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Order.Atoms
import Mathlib.Order.Zorn

/-! # Maximal two-sided ideals and products of central elements -/

noncomputable section
namespace BMSZ.Theory.Central
open scoped Classical

variable {R : Type*} [Ring R] {I M : TwoSidedIdeal R}

/-- A nonempty chain of proper two-sided ideals has a proper upper bound. -/
theorem upper {c : Set (TwoSidedIdeal R)} (hc : IsChain (· ≤ ·) c)
    (hp : ∀ K ∈ c, K ≠ ⊤) (h : c.Nonempty) :
    ∃ U : TwoSidedIdeal R, U ≠ ⊤ ∧ ∀ K ∈ c, K ≤ U := by
  obtain ⟨J,hJ⟩ := h
  let U := TwoSidedIdeal.mk' {x : R | ∃ K ∈ c, x ∈ K}
    ⟨J,hJ,J.zero_mem⟩
    (by
      rintro x y ⟨K,hK,hx⟩ ⟨L,hL,hy⟩
      rcases hc.total hK hL with hkl|hlk
      · exact ⟨L,hL,L.add_mem (hkl hx) hy⟩
      · exact ⟨K,hK,K.add_mem hx (hlk hy)⟩)
    (by rintro _ ⟨K,hK,hx⟩; exact ⟨K,hK,K.neg_mem hx⟩)
    (by rintro x y ⟨K,hK,hy⟩; exact ⟨K,hK,K.mul_mem_left x y hy⟩)
    (by rintro x y ⟨K,hK,hx⟩; exact ⟨K,hK,K.mul_mem_right x y hx⟩)
  have hu (x : R) : x ∈ U ↔ ∃ K ∈ c, x ∈ K :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  refine ⟨U,?_,fun K hK x hx ↦ (hu x).mpr ⟨K,hK,hx⟩⟩
  intro he
  obtain ⟨K,hK,h₁⟩ : ∃ K ∈ c, (1 : R) ∈ K := (hu 1).mp (U.one_mem_iff.mpr he)
  exact hp K hK (K.one_mem_iff.mp h₁)

/-- No chain condition on the enveloping algebra is needed. -/
theorem extend (h : I ≠ ⊤) : ∃ M : TwoSidedIdeal R, I ≤ M ∧ IsCoatom M := by
  have hx : I ∈ {J : TwoSidedIdeal R | J ≠ ⊤} := h
  obtain ⟨M,hle,hM⟩ := zorn_le_nonempty₀ _ (fun _ hs hc y hy ↦
    upper hc (fun _ hk ↦ hs hk) ⟨y,hy⟩) I hx
  refine ⟨M,hle,hM.1,fun J hj ↦ ?_⟩
  by_contra hn
  exact hj.not_ge (hM.2 hn hj.le)

/-- Colon by one central element. -/
def colon (M : TwoSidedIdeal R) (a : R) (ha : ∀ b, b * a = a * b) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x : R | x * a ∈ M}
    (by change (0 : R) * a ∈ M; rw [zero_mul]; exact M.zero_mem)
    (by intro x y hx hy; change (x+y)*a ∈ M; rw [add_mul]; exact M.add_mem hx hy)
    (by intro x hx; change -x*a ∈ M; rw [neg_mul]; exact M.neg_mem hx)
    (by intro x y hy; change x*y*a ∈ M; rw [mul_assoc]; exact M.mul_mem_left _ _ hy)
    (by intro x y hx; change x*y*a ∈ M; rw [mul_assoc,ha y,← mul_assoc]
        exact M.mul_mem_right _ _ hx)

theorem factor (hm : IsCoatom M) {a b : R} (ha : ∀ c, c * a = a * c)
    (h : b * a ∈ M) : a ∈ M ∨ b ∈ M := by
  classical
  by_cases hb : b ∈ M
  · exact Or.inr hb
  have hc (x : R) : x ∈ colon M a ha ↔ x * a ∈ M :=
    TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _
  have hle : M ≤ colon M a ha := fun x hx ↦ (hc x).mpr (M.mul_mem_right _ _ hx)
  have he := hm.2 _ (lt_of_le_not_ge hle fun hn ↦ hb (hn ((hc b).mpr h)))
  have ho : 1 * a ∈ M := (hc 1).mp ((colon M a ha).one_mem_iff.mpr he)
  exact Or.inl (by rwa [one_mul] at ho)

end BMSZ.Theory.Central
