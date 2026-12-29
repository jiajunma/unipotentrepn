import CombUnipotent.LeviExtension.CompactModelOverlap

/-! # Descent of the coefficient operators across the common kernel -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

namespace LeviLaw

/-- Any two lifts give the same operator when the kernel acts
trivially. This allows cancellation of the two central signs. -/
theorem act_same {L : Type} [Group L] (r : H →* L)
    (h : ∀ u ∈ r.ker, ∀ x, X.act u x = x) {a b : H} (e : r a = r b) (x : X.V) :
    X.act a x = X.act b x := by
  have h₁ : b⁻¹ * a ∈ r.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  calc
    X.act a x = X.act (b * (b⁻¹ * a)) x := by rw [mul_inv_cancel_left]
    _ = X.act b (X.act (b⁻¹ * a) x) := by rw [map_mul]; rfl
    _ = X.act b x := by rw [h _ h₁]

/-- A Levi projection modulo the common kernel suffices for
multiplication, including arbitrary extensions on the linear factor. -/
theorem of_quotient {L : Type} [Group L] (r : H →* L) (p : Q →* L)
    (e : ∀ q, r (S.levi q) = p q)
    (h : ∀ u ∈ r.ker, ∀ x, X.act u x = x) : LeviLaw S where
  one := h _ (by rw [MonoidHom.mem_ker,e,map_one])
  mul a b x := by
    have h₁ : r (S.levi (a*b)) = r (S.levi a * S.levi b) := by
      rw [map_mul,e,e,e,map_mul]
    exact (act_same r h h₁ x).trans (by rw [map_mul]; rfl)

theorem of_projection (p : Q →* H) (e : ∀ q, S.levi q = p q) : LeviLaw S :=
  of_quotient (MonoidHom.id H) p e (by
    intro u hu x
    change u = 1 at hu
    rw [hu,map_one]
    rfl)

end LeviLaw

end BMSZ.Theory.LeviExtension
