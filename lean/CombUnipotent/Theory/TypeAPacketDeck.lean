import CombUnipotent.Fock.OppositionDual

/-! # The genuine condition in (2.2) in actual type A group coordinates -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant.Signature

variable {G : Type} [Group G] {g : GroupLabel}

structure Deck (G : Type) [Group G] where
  kernel : Subgroup G
  character : G →* ℂ

def Deck.Genuine (k : Deck G) (X : Action G) : Prop :=
  ∀ x ∈ k.kernel, ∀ v, X.act x v = k.character x • v

def plain (G : Type) [Group G] : Deck G := ⟨⊥,1⟩

theorem plain_genuine (X : Action G) : (plain G).Genuine X := by
  intro x hx v
  obtain rfl : x = 1 := hx
  rw [map_one,map_one,one_smul]
  rfl

def unitary (e : G ≃* group g) : Deck G :=
  ⟨(Opposition.project e).ker,Opposition.character e true⟩

theorem genuine_iff (e : G ≃* group g) (X : Action G) :
    (unitary e).Genuine X ↔ Opposition.Genuine e X := Iff.rfl

theorem linear_genuine {pq : Signs} (e : G ≃* group (false,pq)) (X : Action G) :
    (unitary e).Genuine X := Opposition.genuine_plain (g := (false,pq)) e X

/-- On the cover this element is the nonidentity element over the identity. -/
def centerSign (pq : Signs) : group (true,pq) :=
  ⟨(1,-1),(form_preserved (1 : group (true,pq))),by simp [Phase]⟩

theorem projected (pq : Signs) : Opposition.forget _ (centerSign pq) = 1 := rfl

theorem phase (pq : Signs) : scalar _ (centerSign pq) = -1 := rfl

theorem kernel_eq {pq : Signs} (e : G ≃* group (true,pq)) (x : G) :
    x ∈ (unitary e).kernel ↔ x = 1 ∨ x = e.symm (centerSign pq) := by
  change Opposition.forget _ (e x) = 1 ↔ _
  constructor
  · intro hx
    rcases Opposition.phase_kernel hx with h|h
    · left
      apply e.injective
      rw [map_one]
      exact Opposition.phase_injective (by rw [map_one,hx]) (by rw [map_one,h])
    · right
      apply e.injective
      rw [e.apply_symm_apply]
      exact Opposition.phase_injective (hx.trans (projected _).symm) (h.trans (phase _).symm)
  · rintro (rfl|rfl)
    · rw [map_one,map_one]
    · rw [e.apply_symm_apply,projected]

theorem cover_genuine {pq : Signs} (e : G ≃* group (true,pq)) (X : Action G) :
    (unitary e).Genuine X ↔ ∀ v, X.act (e.symm (centerSign pq)) v = -v := by
  constructor
  · intro h v
    rw [h _ ((kernel_eq e _).mpr (Or.inr rfl))]
    change scalar _ (e (e.symm (centerSign pq))) • v = _
    rw [e.apply_symm_apply,phase,neg_one_smul]
  · intro h x hx v
    rcases (kernel_eq e x).mp hx with rfl|rfl
    · rw [map_one,map_one,one_smul]
      rfl
    · change _ = scalar _ (e (e.symm (centerSign pq))) • v
      rw [h,e.apply_symm_apply,phase,neg_one_smul]

end BMSZ.Theory.TypeAPacket
