import CombUnipotent.Cartans.BRepresentative

/-! # Type B finite orbit quotient and the corrected parameter range -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

variable {T A S R : Type} {p q b : ℕ}

abbrev Index (b t a : ℕ) := {z : ℕ × ℕ // Range b t a z.1 z.2}

abbrev Choice (T A : Type) [Fintype T] [Fintype A] (b : ℕ) :=
  {x : Assignment T A // x.badCount = b}

namespace Choice

variable [Fintype T] [Fintype A]

instance : MulAction (RealWeyl T A S R) (Choice T A b) where
  smul g x := ⟨g • x.val, (x.val.badCount_smul g).trans x.property⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

def index (x : Choice T A b) : Index b (Fintype.card T) (Fintype.card A) :=
  ⟨(x.val.c,x.val.d), by have h := x.val.allowed; rw [x.property] at h; exact h⟩

theorem same_orbit (S R : Type) (x y : Choice T A b) :
    (∃ g : RealWeyl T A S R, g • x = y) ↔ index x = index y := by
  have he : (∃ g : RealWeyl T A S R, g • x = y) ↔
      ∃ g : RealWeyl T A S R, g • x.val = y.val :=
    exists_congr fun _ ↦ Subtype.ext_iff
  rw [he,Assignment.orbit_iff,Subtype.ext_iff]
  change _ ↔ (x.val.c,x.val.d) = (y.val.c,y.val.d)
  rw [Prod.mk.injEq]
  constructor
  · exact fun h ↦ ⟨congrFun h.2 _,congrFun h.2 _⟩
  · rintro ⟨hc,hd⟩
    have hx := x.property
    have hy := y.property
    unfold Assignment.badCount at hx hy
    have ht := x.val.complex_count
    have hu := y.val.complex_count
    have ha := x.val.split_count
    have ha' := y.val.split_count
    constructor
    · funext z
      cases z
      · change x.val.t₁ = y.val.t₁
        omega
      · change x.val.t₂ = y.val.t₂
        omega
    · funext z
      rcases z with _|(_|_)
      · change x.val.a' = y.val.a'
        omega
      · exact hc
      · exact hd

/-- Realization needs enough complex pairs to accommodate the remaining bad coordinates. -/
theorem index_surjective : Function.Surjective (index (T := T) (A := A) (b := b)) := by
  rintro ⟨⟨c,d⟩,h⟩
  obtain ⟨hcd,⟨⟨i,j⟩,⟨hb,ht⟩,_⟩⟩ := range_iff.mp h
  dsimp only at hb ht hcd
  let l := Fintype.card A - (c+d)
  let p : T ≃ Fin i ⊕ Fin j := Fintype.equivOfCardEq (by simp [ht])
  let q : A ≃ (Fin c ⊕ Fin d) ⊕ Fin l :=
    Fintype.equivOfCardEq (by simp [l,Nat.add_sub_of_le hcd])
  let z := base (Fin i) (Fin j) (Fin c) (Fin d) (Fin l)
  have hz := z.reindex_counts p q
  have hn := Assignment.base_counts (Fin i) (Fin j) (Fin c) (Fin d) (Fin l)
  simp only [Fintype.card_fin] at hn
  have hu : (z.reindex p q).t₁ = i := hz.1.trans hn.1
  have hc : (z.reindex p q).c = c := hz.2.1.trans hn.2.1
  have hd : (z.reindex p q).d = d := hz.2.2.trans hn.2.2
  have hx : (z.reindex p q).badCount = b := by rw [Assignment.badCount,hu,hc,hd,hb]
  exact ⟨⟨z.reindex p q,hx⟩,Subtype.ext (Prod.ext hc hd)⟩

def orbits (S R : Type) :
    MulAction.orbitRel.Quotient (RealWeyl T A S R) (Choice T A b) ≃
      Index b (Fintype.card T) (Fintype.card A) := by
  have h (x y : Choice T A b) :
      (MulAction.orbitRel (RealWeyl T A S R) (Choice T A b)) x y ↔ index x = index y :=
    (same_orbit S R y x).trans eq_comm
  refine Equiv.ofBijective (Quotient.lift index (fun x y ↦ (h x y).mp)) ⟨?_,?_⟩
  · rintro ⟨x⟩ ⟨y⟩ he
    exact Quotient.sound ((h x y).mpr he)
  · intro z
    obtain ⟨x,rfl⟩ := index_surjective z
    exact ⟨Quotient.mk _ x,rfl⟩

end Choice

/-- Finite orbits for a fixed Cartan in (8.3). -/
abbrev Cartan.Orbits (x : Cartan p q) (b : ℕ) :=
  MulAction.orbitRel.Quotient (RealWeyl (Fin x.t) (Fin x.a)
    (Fin ((compact p q x).s)) (Fin ((compact p q x).r))) (Choice (Fin x.t) (Fin x.a) b)

def Cartan.indices (x : Cartan p q) (b : ℕ) : x.Orbits b ≃ Index b x.t x.a :=
  (Choice.orbits _ _).trans (Equiv.cast (by rw [Fintype.card_fin,Fintype.card_fin]))

/-- The disjoint union over Cartans, with no extra colors or multiplicities. -/
def parameters (p q b : ℕ) : (Σ x : Cartan p q, x.Orbits b) ≃ Parameter p q b :=
  (sigmaCongrRight fun x ↦ x.indices b).trans {
    toFun := fun z ↦ ⟨z.1,z.2.val.1,z.2.val.2,z.2.property⟩
    invFun := fun z ↦ ⟨z.toCartan,⟨(z.c,z.d),z.allowed⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
  }

/-- The two indices appearing in the two induction formulas of Counting §8.1. -/
def crossIndices (hp : b ≤ p) (hq : b ≤ q) :
    (Σ x : Cartan p q, x.Orbits b) ≃ BadIndex b × GoodIndex (p-b) (q-b) :=
  (parameters p q b).trans (factors hp hq)

end BMSZ.Counting.CartanB
