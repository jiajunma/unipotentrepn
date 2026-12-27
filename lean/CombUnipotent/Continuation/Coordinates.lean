import CombUnipotent.Continuation.ProductAtoms

/-! # Recovering the code of an arbitrary resolution from its Weyl coordinates -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

variable {xs : DualPart} {s : Kind} {G H L : Type} [Group G] [Group H]
  [Finite G] [Fintype L] {φ : H →* G}

/-- Identifications of two groups and the inclusion. No condition on a
representation or its character enters these data. -/
structure Coordinates (φ : H →* G) (xs : DualPart) (s : Kind) where
  ambient : G ≃* factorGroup (Bpart xs s) × factorGroup (Gpart xs s)
  stabilizer : H ≃* (Bpart xs s).subgroup × (Gpart xs s).subgroup
  square (k : H) : ambient (φ k) =
    (put (Bpart xs s) (stabilizer k).1,put (Gpart xs s) (stabilizer k).2)

def changed (xs : DualPart) (s : Kind) (i : Branch) : Bool :=
  decide (Counting.branch (nb xs s) 0 ≠ i)

namespace Coordinates
variable (D : Coordinates φ xs s) (S : Resolution G L) (i : Branch)

abbrev pull (l : L) : Representation ℂ
    (factorGroup (Bpart xs s) × factorGroup (Gpart xs s)) (S.rep l).V :=
  (S.action l).comp D.ambient.symm.toMonoidHom

theorem pull_simple (l : L) : (D.pull S l).IsIrreducible :=
  simple_reindex D.ambient.symm _ (S.simple l)

theorem pull_injective {l m : L} (he : (D.pull S l).character = (D.pull S m).character) :
    l = m := by
  apply distinct_index S
  funext g
  obtain ⟨k,rfl⟩ := D.ambient.symm.surjective g
  exact congrFun he k

theorem pull_surjective {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (factorGroup (Bpart xs s) × factorGroup (Gpart xs s)) V)
    (hi : ρ.IsIrreducible) : ∃ l, (D.pull S l).character = ρ.character := by
  obtain ⟨l,hl,_⟩ := unique_index S _ (simple_reindex D.ambient ρ hi)
  refine ⟨l,?_⟩
  funext k
  exact (congrFun hl (D.ambient.symm k)).trans
    (congrArg ρ.character (D.ambient.apply_symm_apply k))

def Represents (l : L) (z : Symbols.Labels) : Prop :=
  ∃ (p q : Pair) (hp : Ranked (Bpart xs s) p) (hq : Ranked (Gpart xs s) q) (a b : Branch),
    z = name xs s p q a b ∧
    (D.pull S l).character = (item hp hq (changed xs s i) false a b).character

theorem exists_code (l : L) : ∃ z, D.Represents S i l z := by
  obtain ⟨p,q,hp,hq,a,b,he⟩ :=
    item_cover (changed xs s i) false _ (D.pull_simple S l)
  exact ⟨_,p,q,hp,hq,a,b,rfl,he⟩

def code (l : L) := (D.exists_code S i l).choose

theorem represents (l : L) : D.Represents S i l (D.code S i l) :=
  (D.exists_code S i l).choose_spec

theorem code_iff (l : L) {p q : Pair} (hp : Ranked (Bpart xs s) p)
    (hq : Ranked (Gpart xs s) q) (a b : Branch) :
    D.code S i l = name xs s p q a b ↔
      (D.pull S l).character = (item hp hq (changed xs s i) false a b).character := by
  obtain ⟨p',q',hp',hq',a',b',ht,he⟩ := D.represents S i l
  rw [ht,he,item_iff]
  rfl

theorem inj : Function.Injective (D.code S i) := by
  intro l m h
  obtain ⟨p,q,hp,hq,a,b,ht,he⟩ := D.represents S i m
  exact D.pull_injective S (((D.code_iff S i l hp hq a b).mp (h.trans ht)).trans he.symm)

theorem onto {p q : Pair} (hp : Ranked (Bpart xs s) p) (hq : Ranked (Gpart xs s) q)
    (a b : Branch) : ∃ l, D.code S i l = name xs s p q a b := by
  obtain ⟨l,hl⟩ := D.pull_surjective S _ (item_simple hp hq (changed xs s i) false a b)
  exact ⟨l,(D.code_iff S i l hp hq a b).mpr hl⟩

end Coordinates

end BMSZ.Counting.Continuation
