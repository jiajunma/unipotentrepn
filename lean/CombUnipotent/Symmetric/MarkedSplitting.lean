import CombUnipotent.Symmetric.MarkedOrientation
import Mathlib.GroupTheory.SemidirectProduct

/-! # The semidirect product preceding Counting (4.6) in type A -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv
open scoped Classical

variable {n : ℕ} (x : Marked n) (u : Bool) (o : S n)

def imaginaryPart : Subgroup x.bare.stab :=
  (x.imaginaryWeyl u).comap x.bare.stab.subtype

instance imaginary_normal : (x.imaginaryPart u).Normal where
  conj_mem a ha g := by
    change g.val * a.val * g.val⁻¹ ∈ x.imaginaryWeyl u
    apply x.mem_of_linked
    intro i
    obtain ⟨k, rfl⟩ := g.val.surjective i
    rw [Perm.mul_apply, show g.val⁻¹ (g.val k) = k from g.val.symm_apply_apply k, Perm.mul_apply]
    rcases x.linked_of_mem u (g := a.val) ha k with he | he
    · exact Or.inl (congrArg g.val he)
    · exact Or.inr ((x.imaginary_move u g _ _).mpr he)

def positiveStab : Subgroup x.bare.stab where
  carrier := {a | x.chamber u o a.val}
  one_mem' _ _ := Iff.rfl
  mul_mem' {a b} ha hb i j := (ha (b.val i) (b.val j)).trans (hb i j)
  inv_mem' {a} ha i j := by
    change x.positive u o (a.val⁻¹ i) (a.val⁻¹ j) ↔ _
    simpa using (ha (a.val⁻¹ i) (a.val⁻¹ j)).symm

theorem imaginary_disjoint : Disjoint (x.positiveStab u o) (x.imaginaryPart u) := by
  apply Subgroup.disjoint_def.mpr
  intro g hc hw
  apply Subtype.ext
  apply Equiv.ext
  intro i
  change g.val i = i
  rcases x.linked_of_mem u (g := g.val) hw i with h | h
  · exact h.symm
  cases u
  · obtain ⟨hne, hi⟩ := (x.linear_iff _ _).mp h
    have hp := x.preserves_first o g hc i
    rw [← hi, x.mate_first o _ (by rw [hi]; exact hne.symm)] at hp
    exfalso
    tauto
  · exact x.fixes_singles o g hc i ((x.unitary_iff _ _).mp h).2.1

theorem complementary : (x.positiveStab u o).IsComplement' (x.imaginaryPart u) := by
  refine ⟨Subgroup.mul_injective_of_disjoint (x.imaginary_disjoint u o), fun g ↦ ?_⟩
  obtain ⟨b, a, hb, ha, he⟩ := x.imaginary_factor o g u
  exact ⟨(⟨b, hb⟩, ⟨a, ha⟩), he.symm⟩

def splitting := SemidirectProduct.mulEquivSubgroup (x.complementary u o).symm

end BMSZ.Counting.Symmetric.Marked
