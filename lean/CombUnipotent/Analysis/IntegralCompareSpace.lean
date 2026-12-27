import CombUnipotent.Analysis.IntegralCompareRelateAlgebra

/-! # The comparison filtration on each associated graded module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  {F G : Layers V X}
variable {k l : ℤ} {x x' : F.Gr} {y y' : G.Gr}

def compare (F G : Layers V X) (ha : F.act = G.act) (k : ℤ) : Submodule (Poly V) F.Gr where
  carrier := {x | ∃ y, F.Related G k x y}
  zero_mem' := ⟨0, Related.zero⟩
  add_mem' := by
    rintro x x' ⟨y,h⟩ ⟨y',h'⟩
    exact ⟨y+y',h.add h'⟩
  smul_mem' := by
    rintro p x ⟨y,h⟩
    exact ⟨p • y,h.poly ha p⟩

variable (ha : F.act = G.act)

theorem mem_compare : x ∈ F.compare G ha k ↔ ∃ y, F.Related G k x y := Iff.rfl

theorem compare_mono : Monotone (F.compare G ha) := by
  intro k l hl x hx
  obtain ⟨z,hz,h⟩ := related_some.mp ((mem_compare ha).mp hx)
  exact related_some.mpr ⟨z,hz,h.mono hl⟩

theorem related_kernel : F.Related G k x 0 ↔ x ∈ F.compare G ha (k-1) :=
  related_zero_iff

theorem related_cokernel : F.Related G k 0 y ↔ y ∈ G.compare F ha.symm (-k-1) :=
  related_swap.trans (related_kernel ha.symm)

variable {H K D : Type*} [Group H] [Group K] [Fintype D] [TopologicalSpace X]
  {P : Paths V H D} {i : K →* H} {t : H → X →L[ℂ] X}

theorem compare_stable (hF : Good P i t F) (hG : Good P i t G) (k : ℤ) :
    Stable hF.compact (F.compare G ha k) := by
  rintro u x ⟨y,h⟩
  exact ⟨_,h.compact hF hG u⟩

theorem Good.act_eq [SeparatingDual ℂ X] (hF : Good P i t F) (hG : Good P i t G) :
    F.act = G.act := by
  obtain ⟨A,hA⟩ := hF.differential
  obtain ⟨B,hB⟩ := hG.differential
  rw [← hA,← hB]
  funext a
  exact LinearMap.ext (A.intertwines_act (ContinuousLinearMap.id ℂ X)
    (fun _ _ ↦ rfl) B a)

end BMSZ.Analysis.SectionTen.Moment.Layers
