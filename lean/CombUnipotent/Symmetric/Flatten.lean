import CombUnipotent.Symmetric.Ranked

/-! # Summation over all real and unitary Cartan indices with the exact signature -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

abbrev Slots (p : Nat.Partition n) (unitary : Bool) :=
  Σ x : Profile n, Fin ((x.inducer unitary).mult p)

abbrev Paths (P : YoungDiagram) (unitary : Bool) :=
  Σ T : Matching.Pair, Fin (weight unitary P T)

abbrev Intermediate (x : Profile n) (P : YoungDiagram) (unitary : Bool) :=
  Σ u : Nat.Partition (2*x.t), Σ v : Nat.Partition x.mid,
    Fin (weight unitary P (partitionDiagram u,partitionDiagram v))

def expand (p : Nat.Partition n) (unitary : Bool) (x : Profile n) :
    Fin ((x.inducer unitary).mult p) ≃ Intermediate x (partitionDiagram p) unitary :=
  Fintype.equivOfCardEq (by simp [Intermediate,Fintype.card_sigma,profile_mult])

def insert (P : YoungDiagram) (unitary : Bool)
    (w : Σ x : Profile n, Intermediate x P unitary) : Paths P unitary :=
  ⟨forget ⟨w.1,w.2.1,w.2.2.1⟩,w.2.2.2⟩

theorem insert_injective (P : YoungDiagram) (unitary : Bool) :
    Function.Injective (insert (n := n) P unitary) := by
  rintro ⟨x,p,q,i⟩ ⟨y,r,s,j⟩ h
  have he : (⟨x,p,q⟩ : Ranked n) = ⟨y,r,s⟩ := forget_injective (congrArg Sigma.fst h)
  obtain rfl : x = y := congrArg Sigma.fst he
  have h₁ := Sigma.mk.inj_iff.mp he
  have h₂ : (p,q) = (r,s) := eq_of_heq h₁.2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
  have hij : i = j := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rw [hij]

theorem insert_surjective (p : Nat.Partition n) (unitary : Bool) :
    Function.Surjective (insert (n := n) (partitionDiagram p) unitary) := by
  rintro ⟨T,i⟩
  obtain ⟨⟨x,u,v⟩,rfl⟩ := supported (unitary := unitary) (T := T)
    (partitionDiagram_card p) (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  exact ⟨⟨x,u,v,i⟩,rfl⟩

def paths (p : Nat.Partition n) (unitary : Bool) :
    Slots p unitary ≃ Paths (partitionDiagram p) unitary :=
  (Equiv.sigmaCongrRight (expand p unitary)).trans
    (Equiv.ofBijective _ ⟨insert_injective _ _,insert_surjective p unitary⟩)

theorem path_sign (p : Nat.Partition n) (w : Slots p true) :
    Matching.indexSig (partitionDiagram p) (paths p true w).1 = w.1.signature := by
  obtain ⟨x,i⟩ := w
  let a := expand p true x i
  exact forget_sign ⟨x,a.1,a.2.1⟩ (partitionDiagram_card p)

def selected (p : Nat.Partition n) (pq : Orbit.Signs) :
    {w : Slots p true // w.1.signature = pq} ≃ Matching.UnitaryAt (partitionDiagram p) pq :=
  (paths p true).subtypeEquiv (fun x ↦ (congrArg (· = pq) (path_sign p x).symm).to_iff)

end BMSZ.Counting.Symmetric
