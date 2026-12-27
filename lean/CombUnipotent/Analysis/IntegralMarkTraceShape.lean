import CombUnipotent.Orbit.ComplexPartition
import CombUnipotent.Analysis.IntegralMarkTraceCancel

/-! # The actual moment shapes and defect from the graded rows -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace.MomentTangent
open BMSZ.Analysis.SectionTen.Moment

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {p : Module.End ℂ V} {q : Module.End ℂ W}
  {U A : Submodule ℂ V} {Z : Submodule ℂ W}

open BMSZ.Orbit.SYD BMSZ.Orbit.MYD BMSZ.Orbit.MYD.Theta _root_.ILS
variable {E F R : ILS} {γ : RootType} {n : ℕ} {a : ℂ} {j : ℤ}

variable {x : Module.End ℂ V}

theorem range_layer (he : x ∈ C.p) (n : ℕ) :
    powerRank x n = finrank ℂ (layer C x n 1) + finrank ℂ (layer C x n (-1)) := by
  have hh : layer C x n 1 ⊔ layer C x n (-1) = range (x^n) := by
    refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
    intro y hy
    have hs := range_grade he n hy
    have h (a : ℂ) (ha : a*a = 1) :
        (2⁻¹:ℂ) • (y + a • C.S y) ∈ layer C x n a :=
      Submodule.smul_mem _ _ ⟨Module.End.mem_eigenspace_iff.mpr (grade_project C ha _),
        Submodule.add_mem _ hy (Submodule.smul_mem _ _ hs)⟩
    refine Submodule.mem_sup.mpr ⟨_,h 1 (by simp),_,h (-1) (by simp),?_⟩
    rw [← smul_add,one_smul,neg_one_smul,add_add_add_comm,add_neg_cancel,add_zero,← two_smul ℂ,
      inv_smul_smul₀ two_ne_zero]
  have hz : Disjoint (layer C x n 1) (layer C x n (-1)) :=
    C.grading_isCompl.disjoint.mono inf_le_left inf_le_left
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (layer C x n 1) (layer C x n (-1))
  rwa [hh,hz.eq_bot,finrank_bot,add_zero] at ht

theorem drop_columns (E : SYD) (n : ℕ) : cols (E.drop n) = E.cols.drop n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← List.tail_drop,← List.tail_drop,← tail_cols,ih]

theorem diagram_columns (he : x ∈ C.p) (hn : IsNilpotent x) (hE : Fits C x E) :
    HasColumns x (cols E.unmark) := by
  intro n
  obtain ⟨hp,hq,_⟩ := dimension_step he hn hE n
  rw [range_layer he n,hp,hq,sig_total,drop_columns]

theorem shape_of_fit (he : x ∈ C.p) {xs : DualPart} (hx : HasColumns x xs) (hE : Fits C x E) :
    HasShape E.unmark xs := (diagram_columns he hx.nilpotent hE).unique hx

theorem defect_eq {xs : DualPart} (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hx : HasColumns (C.momentLeft D f) xs) (hE : Fits D (C.momentRight D f) E)
    (hF : Fits C (C.momentLeft D f) F) (hk : ker f = ker (C.momentLeft D f)) :
    finrank ℂ W - xs.tail.sum =
      (sig E.unmark - sig F.unmark.tail).1 + (sig E.unmark - sig F.unmark.tail).2 := by
  have he := signature_eq (C.momentRight_mem_p D hd f hf)
    ((C.isNilpotent_momentLeft_iff D f).mp hx.nilpotent) hE
  have hs := D.gradingSignature_sum
  rw [he] at hs
  have ht : HasShape F.unmark.tail xs.tail := by
    intro i
    rw [← tail_cols,← get_tail,← get_tail]
    exact shape_of_fit (C.momentLeft_mem_p D hd f hf) hx hF (i+1)
  have hh := sig_total F.unmark.tail
  rw [ht.size hx.sorted.pairwise.tail.sortedGE] at hh
  have hu := (signed_descent hd hf hk hE hF).cut.sign
  obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hu
  simp only [Prod.fst_add,Prod.snd_add] at h₁ h₂
  omega

end BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
