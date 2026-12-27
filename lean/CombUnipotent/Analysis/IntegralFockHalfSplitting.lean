import CombUnipotent.Analysis.IntegralFockHalfCharacter

/-! # Compact normalization of both projective factors in every signature -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two
open SectionTen.Moment.Fock.Schrodinger.Half

universe w

variable {G H K L : Type*} [Group G] [Group H] [Group K] [Group L]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace L]
  {V W : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {M : C.MatrixModel K} {N : D.MatrixModel L}
  {a s : Signature} {X : Extension G M a} {Y : Extension H N s} {l : ℕ}
  (R : DualMotion X.defining Y.defining l)
  [IsTopologicalGroup K] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [IsTopologicalGroup L] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  (hf : (X.cover.proj.ker : Set G).Finite) (hf' : (Y.cover.proj.ker : Set H).Finite)
  (A : CompactLine X.defining) (B : CompactLine Y.defining)

omit [FiniteDimensional ℂ V] [IsTopologicalGroup K] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [IsTopologicalGroup L] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] in
theorem unbalanced_active (h : C.IsHoweDual D) (hp : Polar.Lie.Matched C a)
    (hq : Polar.Lie.Matched D s) (hn : s.p ≠ s.q) : unitaryGrade a.kind := by
  by_contra hu
  have hc : C.d = 1 := by
    rw [hp.d]
    cases e : a.kind <;> simp_all [Polar.Lie.grading,unitaryGrade]
  have he : D.d = -1 := h.d_eq.trans (congrArg Neg.neg hc)
  have e := D.gradingSignature_eq_of_d_neg he
  rw [hq.signature] at e
  exact hn e

omit [IsTopologicalGroup L] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] in
include hf in
theorem first_split (ht : Fock.Matching a s) (hn : s.p ≠ s.q) :
    ∃ u : R.first.Split, ∀ g ∈ Kernel.compact X.defining.data.rep,
      (u.z g : ℂ) = A.value g ^ (-exponent a.kind (imbalance s)) := by
  have : Finite X.defining.data.rep.ker := X.finite_defining hf
  have hu := unbalanced_active R.howe X.matched Y.matched hn
  have hm (g k : G) (hk : k ∈ Kernel.compact X.defining.data.rep) :
      factor R.first R.onFirst (g*k) = factor R.first R.onFirst g * factor R.first R.onFirst k := by
    refine factor_mul _ _ (R.first_unitary k hk) ?_ ?_
    · rw [DualMotion.onFirst,DualMotion.onFirst,DualMotion.onFirst,map_mul,← pair_mul,one_mul]
    exact X.defining.space.howeAction_mem_compactGroup Y.defining.space R.howe
      (a := (X.defining.data.rep k).val) (b := (1 : Y.defining.space.realGroup).val)
      hk Y.defining.space.compactGroup.one_mem
  let χ := X.line_power A (-exponent a.kind (imbalance s))
  have hs (k : Kernel.compact X.defining.data.rep) :
      χ k ^ 2 * factor R.first R.onFirst k = 1 := by
    rw [factor_compact _ _ _ (R.first_unitary _ k.property)]
    rw [show χ k = A.value k.val ^ (-exponent a.kind (imbalance s)) from rfl]
    rw [Fock.left_square (A := X.defining) (X := Y.defining) R.howe X.matched Y.matched ht A k.property]
    unfold Fock.squareValue
    rw [Fock.full_active _ k.property (A.phase hu),Fock.full_one,one_pow,one_pow,mul_one,mul_one]
    exact det_inverse R.howe _ _ _ _
  obtain ⟨u,e⟩ := X.split_of_square hf R.first _ R.first_unitary hm
    (fun U ↦ R.advance_first U X.inverter_matrix) χ (X.continuous_line_power hf A hu _) hs
  exact ⟨u,fun g hg ↦ e ⟨g,hg⟩⟩

omit [IsTopologicalGroup K] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
include hf' in
theorem last_split (ht : Fock.Matching a s) (hn : a.p ≠ a.q) :
    ∃ u : R.last.Split, ∀ g ∈ Kernel.compact Y.defining.data.rep,
      (u.z g : ℂ) = B.value g ^ exponent s.kind (imbalance a) := by
  have : Finite Y.defining.data.rep.ker := Y.finite_defining hf'
  have hu := unbalanced_active R.howe.symm Y.matched X.matched hn
  have hm (g k : H) (hk : k ∈ Kernel.compact Y.defining.data.rep) :
      factor R.last R.onLast (g*k) = factor R.last R.onLast g * factor R.last R.onLast k := by
    refine factor_mul _ _ (R.last_unitary k hk) ?_ ?_
    · rw [DualMotion.onLast,DualMotion.onLast,DualMotion.onLast,map_mul,← pair_mul,one_mul]
    exact X.defining.space.howeAction_mem_compactGroup Y.defining.space R.howe
      (a := (1 : X.defining.space.realGroup).val) (b := (Y.defining.data.rep k).val)
      X.defining.space.compactGroup.one_mem hk
  let χ := Y.line_power B (exponent s.kind (imbalance a))
  have hs (k : Kernel.compact Y.defining.data.rep) :
      χ k ^ 2 * factor R.last R.onLast k = 1 := by
    rw [factor_compact _ _ _ (R.last_unitary _ k.property)]
    rw [show χ k = B.value k.val ^ exponent s.kind (imbalance a) from rfl]
    rw [Fock.right_square (A := X.defining) (X := Y.defining) R.howe X.matched Y.matched ht B k.property]
    unfold Fock.squareValue
    rw [Fock.full_active _ k.property (B.phase hu),Fock.full_one,one_pow,one_pow,mul_one,mul_one]
    exact det_inverse R.howe _ _ _ _
  obtain ⟨u,e⟩ := Y.split_of_square hf' R.last _ R.last_unitary hm
    (fun U ↦ R.advance_last U Y.inverter_matrix) χ (Y.continuous_line_power hf' B hu _) hs
  exact ⟨u,fun g hg ↦ e ⟨g,hg⟩⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
