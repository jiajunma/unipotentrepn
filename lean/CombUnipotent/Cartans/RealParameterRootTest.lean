import CombUnipotent.Cartans.RealParameterRootSpan

/-! # A parity test in the root lattice, including low orthogonal rank -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

variable {I : Type} {s : Analysis.Kind}

variable [Fintype I]

theorem expand (x : I → ℤ) : ∑ i, x i • axis i = x := by
  ext i
  simp [axis,Pi.single_apply]

theorem all_mem (x : I → ℤ) : x ∈ rootSpan .B I := by
  rw [← expand x]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (axis_mem i)

theorem mem_of_even (h : wide s I) (x : I → ℤ) (hx : Even (total x)) :
    x ∈ rootSpan s I := by
  by_cases hd : Nonempty I
  case neg =>
    let := not_nonempty_iff.mp hd
    rw [← expand x, Fintype.sum_empty]
    exact Submodule.zero_mem _
  obtain ⟨i⟩ := hd
  have he : total x • axis i ∈ rootSpan s I := by
    obtain ⟨k,hk⟩ := hx
    rw [hk,add_smul,← smul_add]
    exact Submodule.smul_mem _ _ (twice_mem h i)
  have hd : ∑ j, x j • (axis j - axis i) ∈ rootSpan s I :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (diff_mem s j i)
  simp only [smul_sub,sum_sub_distrib,expand,← sum_smul] at hd
  exact ((rootSpan s I).sub_mem_iff_left he).mp hd

theorem mem_iff (h : wide s I) (x : I → ℤ) :
    x ∈ rootSpan s I ↔ s = .B ∨ Even (total x) := by
  constructor
  · exact fun hx ↦ or_iff_not_imp_left.mpr fun hs ↦ even_of_mem hs hx
  · rintro (rfl|hx)
    · exact all_mem x
    · exact mem_of_even h x hx

end BMSZ.Counting.RealTorus.Coherent.Signed
