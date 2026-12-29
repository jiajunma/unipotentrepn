import CombUnipotent.AC.CentralPowers
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations

/-! # The saturated special fibre and ordinary ideal-power torsion -/

noncomputable section
namespace BMSZ.AC.Saturation
open Module

variable {B A : Type} [Ring B] [CommRing A]

/-- Presentation of a commutative special fibre of B at a central parameter. -/
structure SpecialFibre (z : Parameter B) (A : Type) [CommRing A] where
  reduce : B →+* A
  onto : Function.Surjective reduce
  kernel : ∀ x, x ∈ z.power 1 ↔ reduce x = 0

/-- Torsion supported on the complement of the chosen open set. -/
def torsion (I : Ideal A) : Ideal A := sat I ⊥

theorem words_zero (I : Ideal A) (n : ℕ) (x : A) :
    x ∈ words I ⊥ n ↔ ∀ a ∈ I^n, a*x = 0 := by
  induction n generalizing x with
  | zero =>
    change x ∈ (⊥ : Ideal A) ↔ _
    rw [Ideal.mem_bot,pow_zero,Ideal.one_eq_top]
    exact ⟨fun h a _ ↦ by rw [h,mul_zero],fun h ↦ by simpa using h 1 Submodule.mem_top⟩
  | succ n ih =>
    rw [words_succ,pow_succ]
    constructor
    · intro h a ha
      refine Submodule.mul_induction_on ha ?_ ?_
      · intro b hb c hc
        rw [mul_assoc]
        exact (ih _).mp (h c hc) b hb
      intro b c hb hc
      rw [add_mul,hb,hc,zero_add]
    intro h b hb
    apply (ih _).mpr
    intro a ha
    rw [← mul_assoc]
    exact h _ (Ideal.mul_mem_mul ha hb)

theorem mem_torsion (I : Ideal A) (x : A) :
    x ∈ torsion I ↔ ∃ n : ℕ, ∀ a ∈ I^n, a*x = 0 :=
  exists_congr fun n ↦ words_zero I n x

namespace SpecialFibre
variable {z : Parameter B} (p : SpecialFibre z A) (I : Ideal A)

theorem reduces (m : ℕ) (x : B) :
    x ∈ words (I.comap p.reduce) (z.power 1) m ↔ p.reduce x ∈ words I ⊥ m := by
  induction m generalizing x with
  | zero => exact p.kernel x
  | succ m ih =>
    rw [words_succ,words_succ]
    constructor
    · intro h b hb
      obtain ⟨a,rfl⟩ := p.onto b
      rw [← map_mul]
      exact (ih _).mp (h a hb)
    intro h a ha
    apply (ih _).mpr
    rw [map_mul]
    exact h _ ha

theorem torsion_iff (x : B) :
    x ∈ z.level (I.comap p.reduce) 1 ↔ p.reduce x ∈ torsion I :=
  exists_congr fun m ↦ p.reduces I m x

/-- The last step only needs containment at one fixed saturated level. -/
theorem nilpotent_of_le [IsNoetherianRing B] {n : ℕ}
    (h : z.level (I.comap p.reduce) n ≤ z.power 1) :
    (torsion I)^n = ⊥ := by
  have aux (m : ℕ) (y : A) (hy : y ∈ (torsion I)^m) :
      ∃ b ∈ z.level (I.comap p.reduce) m, p.reduce b = y := by
    induction m generalizing y with
    | zero =>
      obtain ⟨b,hb⟩ := p.onto y
      exact ⟨b,z.level_zero _ b,hb⟩
    | succ m ih =>
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy ?_ ?_
      · intro a ha b hb
        obtain ⟨u,hu,rfl⟩ := ih a ha
        obtain ⟨v,rfl⟩ := p.onto b
        exact ⟨u*v,z.product _ hu ((p.torsion_iff I _).mpr hb),map_mul _ _ _⟩
      rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨x+y,(z.level _ _).add_mem hx hy,map_add _ _ _⟩
  apply le_bot_iff.mp
  intro y hy
  obtain ⟨b,hb,rfl⟩ := aux n y hy
  exact (p.kernel b).mp (h hb)

end SpecialFibre

end BMSZ.AC.Saturation
