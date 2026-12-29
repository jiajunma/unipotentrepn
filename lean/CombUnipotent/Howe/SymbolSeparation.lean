import CombUnipotent.Howe.SymbolCartan
import CombUnipotent.Howe.SymbolPolarization

/-!
# A central element is determined by the characters on all Verma modules

The calculation is on the ordinary center before passage to the
invariants of the component group. Empty positive systems are allowed.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace LieData
variable {D : LieData} (z : Subalgebra.center ℂ D.U)

theorem symbols_zero (h : D.Reductive)
    (hz : ∀ d : ℕ, ∀ f : Dual ℂ D.L, (⇑f : D.L → ℂ)^d ∈ D.killedSymbols z d) :
    z = 0 := by
  let I := Fin (finrank ℂ D.L)
  let b : Basis I ℂ D.L := finBasis ℂ _
  have hw : Function.Bijective (fun j : Multiset I ↦ (j.toList : Multiset I)) := by
    simp only [Multiset.coe_toList]
    exact Function.bijective_id
  let c := Word.basis b 0 h Multiset.toList hw
  have hc (j) : c j = word D.gen (j.toList.map b) := by
    have he : D.shifted b 0 = D.gen ∘ b := by
      ext i
      rw [shifted,letter,Pi.zero_apply,map_zero,sub_zero]
      rfl
    rw [show c j = _ from Word.basis_eq b 0 h Multiset.toList hw j,he,word,word,List.map_map]
  let p := c.repr z.val
  have hp : p.support = ∅ := by
    by_contra hn
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image p.support (fun j ↦ j.toList.length)
      (Finset.ne_empty_iff_nonempty.mp hn)
    let d := i.toList.length
    let s := p.support.filter fun j ↦ j.toList.length = d
    have hu (x : I → ℂ) : ∑ j ∈ s, p j * (j.toList.map x).prod = 0 := by
      let f : Dual ℂ D.L := b.constr ℂ x
      have hf : f ∘ b = x := funext fun a ↦ b.constr_basis ℂ x a
      obtain ⟨t,ht,he,htop⟩ := hz d f
      have ht' (y) : t (D.gen y ^ d) = 1 * f y ^ d := by rw [htop,Pi.pow_apply,one_mul]
      have ht0 : t (∑ j ∈ p.support, p j • c j) = 0 :=
        (congrArg t (c.linearCombination_repr z.val)).trans he
      rw [map_sum] at ht0
      unfold s
      rw [Finset.sum_filter]
      refine Eq.trans ?_ ht0
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_smul,smul_eq_mul,hc]
      split_ifs with e
      · rw [ht.polarize f 1 ht' _ (by rwa [List.length_map]),one_mul,
          word,List.map_map,hf]
      rw [ht _ (by rw [List.length_map];exact lt_of_le_of_ne (hm j hj) e),mul_zero]
    exact (Finsupp.mem_support_iff.mp hi)
      (Word.separate Multiset.toList hw.1 s p hu i (Finset.mem_filter.mpr ⟨hi,rfl⟩))
  apply Subtype.ext
  change z.val = 0
  apply c.repr.injective
  rw [map_zero]
  exact Finsupp.support_eq_empty.mp hp

end LieData
namespace Flag.Roots
variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem canonical_zero (z : Subalgebra.center ℂ D.U)
    (hz : ∀ ν : B.Weight, R.canonical.χ ν z = 0) : z = 0 :=
  D.symbols_zero z B.reductive (fun d ↦ R.all_symbols z d (R.cartan_symbol z hz d))

theorem canonical_separates (z z' : Subalgebra.center ℂ D.U)
    (h : ∀ ν : B.Weight, R.canonical.χ ν z = R.canonical.χ ν z') : z = z' := by
  apply sub_eq_zero.mp
  exact R.canonical_zero _ (fun ν ↦ by rw [map_sub,h,sub_self])

end Flag.Roots
end BMSZ.Counting.Continuation.AV
