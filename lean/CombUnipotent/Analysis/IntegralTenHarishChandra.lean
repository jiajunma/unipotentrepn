import CombUnipotent.Analysis.IntegralTenRanks

/-! # Przebinda’s spectral map in the good-parity induction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

namespace Neutral
open RootDensity

variable {s a : Signature} {x : ℕ} {xs : DualPart}

def values (xs : DualPart) := (parameter xs).map Int.ofNat

@[simp] theorem values_length (xs : DualPart) : (values xs).length = xs.sum/2 := by
  simp [values]

variable (h : Delete s a x xs)
include h

theorem Delete.tail_eq :
    tail s a = (rowWeights x).map Int.ofNat ++ List.replicate (jump s a - x/2) 0 := by
  obtain ⟨hl,hu,_⟩ := h.jump_eq
  have he : (List.range (x/2)).map (entry s.kind s.dim a.dim) =
      (rowWeights x).map Int.ofNat := by
    rw [rowWeights,List.map_map]
    apply List.map_congr_left
    intro i hi
    rw [h.entry_eq,Function.comp_apply]
    change (x : ℤ)-1-2*i = ((x-1-2*i : ℕ) : ℤ)
    have := List.mem_range.mp hi
    omega
  unfold tail
  rcases hl.eq_or_lt with hv|hv
  · rw [← hv,Nat.sub_self,List.replicate_zero,List.append_nil,he]
  · have he' : jump s a = x/2 + 1 := by omega
    rw [he',List.range_succ,List.map_append,he,List.map_singleton,
      h.entry_eq,show x/2 + 1 - x/2 = 1 by omega]
    have : (x : ℤ) - 1 - 2 * (x/2 : ℕ) = 0 := by omega
    rw [this]
    rfl

/-- The ordered embedding followed by the standard translation at the new
coordinates recovers the half-neutral parameter modulo the Weyl group. -/
theorem Delete.parameter_perm :
    (values xs ++ tail s a).Perm (values (x :: xs)) := by
  have he := h.jump_eq.2.2
  simp only [values,parameter,positives_cons,he,List.replicate_add,List.map_append,
    List.map_replicate,h.tail_eq]
  rw [← List.append_assoc,← List.append_assoc]
  apply List.Perm.append_right
  conv_rhs => rw [List.append_assoc]
  exact List.perm_append_comm

end Neutral

end InductionStep

end BMSZ.Analysis.SectionTen
