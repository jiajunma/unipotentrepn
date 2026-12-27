import CombUnipotent.Cartans.FamilyCharts
import CombUnipotent.Cartans.EvenSubgroups

/-! # Recovering all source fibres, including empty and split fibres -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

variable {G H Z Y K : Type} [Group G] [Group H]
  {j : G → H} {U : Z → Row G} {R : Row H}

def DoubleCosets.pull (D : DoubleCosets j U R) (f : Y → Z) (h : Function.Bijective f) :
    DoubleCosets j (fun y ↦ U (f y)) R where
  chart y := D.chart (f y)
  square y := D.square (f y)
  apart y y' a b c he := h.1 (D.apart (f y) (f y') a b c he)
  cover w := by
    obtain ⟨z,u,k,hk⟩ := D.cover w
    obtain ⟨y,rfl⟩ := h.2 z
    exact ⟨y,u,k,hk⟩

/-- A match of one enlarged orbit with the proposed row of inducing characters. -/
def Aligned (j : G → H) (U : Row G) (R : Option (Row H)) : Prop :=
  ∃ S, R = some S ∧ Nonempty (RowChange j U S)

/-- An injection into the list of source rows. Missing rows must be empty. -/
structure Family (j : G → H) (U : Z → Row G) (R : K → Option (Row H)) where
  place : Z → K
  inj : Function.Injective place
  row (z : Z) : Aligned j (U z) (R (place z))
  empty (k : K) (h : ¬ ∃ z, place z = k) : R k = none

namespace Family
variable {A : K → Option (Row H)} (D : Family j U A)

def full (π : Z ≃ K) (hr : ∀ z, Aligned j (U z) (A (π z))) : Family j U A :=
  ⟨π,π.injective,hr,fun k h ↦ (h (π.surjective k)).elim⟩

def active {ok : K → Prop} (π : Z ≃ {k // ok k})
    (hr : ∀ z, Aligned j (U z) (A (π z).val)) (hz : ∀ k, ¬ok k → A k = none) :
    Family j U A where
  place z := (π z).val
  inj _ _ h := π.injective (Subtype.ext h)
  row := hr
  empty k h := hz k fun hk ↦ h ⟨π.symm ⟨k,hk⟩,congrArg Subtype.val (π.apply_symm_apply _)⟩

theorem matching (k : K) :
    Matched j (fun z : {x // D.place x = k} ↦ U z.val) (A k) := by
  by_cases h : ∃ z, D.place z = k
  · obtain ⟨z,rfl⟩ := h
    obtain ⟨S,hS,⟨E⟩⟩ := D.row z
    rw [hS]
    let f (_ : {x // D.place x = D.place z}) := ()
    have hf : Function.Bijective f :=
      ⟨fun x y _ ↦ Subtype.ext (D.inj (x.property.trans y.property.symm)),
        fun _ ↦ ⟨⟨z,rfl⟩,rfl⟩⟩
    have hu : (fun x : {x // D.place x = D.place z} ↦ U x.val) = fun _ ↦ U z :=
      funext fun x ↦ congrArg U (D.inj x.property)
    rw [hu]
    exact ⟨(E.one.pull f hf).matching⟩
  · rw [D.empty k h]
    exact (show IsEmpty {x // D.place x = k} from ⟨fun x ↦ h ⟨x.val,x.property⟩⟩)

theorem divide {L : Z → Type} (V : ∀ z, L z → Row G)
    (hs : ∀ z, DoubleCosets id (V z) (U z)) (k : K) :
    Matched j (fun a : {x : Σ z, L z // D.place x.1 = k} ↦ V a.val.1 a.val.2) (A k) := by
  by_cases h : ∃ z, D.place z = k
  · obtain ⟨z,rfl⟩ := h
    obtain ⟨S,hS,⟨E⟩⟩ := D.row z
    rw [hS]
    let f (y : {x : Σ z, L z // D.place x.1 = D.place z}) : L z :=
      (D.inj y.property) ▸ y.val.2
    have he (y : {x : Σ z, L z // D.place x.1 = D.place z}) :
        Sigma.mk z (f y) = y.val := by
      rcases y with ⟨⟨a,b⟩,ha⟩
      obtain rfl : a = z := D.inj ha
      rfl
    have hf : Function.Bijective f :=
      ⟨fun x y hxy ↦ Subtype.ext ((he x).symm.trans ((congrArg _ hxy).trans (he y))),
        fun x ↦ ⟨⟨⟨z,x⟩,rfl⟩,rfl⟩⟩
    have hv : (fun a : {x : Σ z, L z // D.place x.1 = D.place z} ↦ V a.val.1 a.val.2) =
        fun a ↦ V z (f a) := funext fun a ↦
      congrArg (fun x : Σ z, L z ↦ V x.1 x.2) (he a).symm
    rw [hv]
    exact ⟨((E.after (hs z)).pull f hf).matching⟩
  · rw [D.empty k h]
    exact (show IsEmpty {x : Σ z, L z // D.place x.1 = k} from
      ⟨fun x ↦ h ⟨x.val.1,x.property⟩⟩)

end Family

end BMSZ.Counting.Cartans
