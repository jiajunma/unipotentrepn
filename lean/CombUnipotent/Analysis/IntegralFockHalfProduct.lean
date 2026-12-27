import CombUnipotent.Analysis.IntegralFockHalfDescent

/-! # The multiplier squared is the coboundary of the compressed vacuum coefficient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
open Module Symplectic OrthogonalSum Heisenberg

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {C : ClassicalSpace E} {G : Type*} [Group G] [TopologicalSpace G]
  (A : Canonical.Action G l) (f : G → C.realGroup)

theorem block_mul (g h : C.realGroup) (hh : h.val ∈ C.compactGroup) :
    block (g*h) = block g * block h := by
  apply LinearMap.ext
  intro x
  have he : C.S (h.val (minus C x)) = -h.val (minus C x) := by
    rw [S_comm C h hh,S_minus,map_neg]
  rw [mul_apply_eq_comp,block_apply,block_apply,plus_block,block_apply,
    minus_fixed _ he,map_add (minus C),minus_kills C (S_plus _ _),minus_fixed C he,zero_add]
  rfl

theorem factor_mul {g h : G} (hu : (A.lift h).UnitaryFrame)
    (hm : f (g*h) = f g * f h) (hh : (f h).val ∈ C.compactGroup) :
    factor A f (g*h) = factor A f g * factor A f h := by
  have hv := A.phase_spec g h (Vacuum.vector l)
  rw [A.fixed _ hu,A.trivial_right hu,Circle.coe_one,one_smul] at hv
  rw [factor_compact _ _ _ hu,factor,factor,Implementer.value,← hv,hm,
    block_mul _ _ hh,map_mul,mul_assoc]
  rfl

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic Symplectic.Two ClassicalSpace
  SectionTen.Moment.Fock.Schrodinger

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) [IsTopologicalGroup G] [T2Space G]

variable (hf : (X.cover.proj.ker : Set G).Finite)
  {l : ℕ} (A : Canonical.Action G l) (Q : G → ℂ)
  (hk : ∀ k ∈ Kernel.compact X.defining.data.rep, (A.lift k).UnitaryFrame)
  (hm : ∀ g k, k ∈ Kernel.compact X.defining.data.rep → Q (g*k) = Q g * Q k)
  (ht : ∀ {γ : ℝ → G}, SectionTen.Moment.Fock.Schrodinger.Axis X.defining.data.rep γ →
    ∀ g u, (A.phase g (γ u) : ℂ)^2 * Q (g * γ u) = Q g)

include hf hk hm ht in
theorem square_multiplier [LocallyCompactSpace G] (g h : G) :
    (A.phase g h : ℂ)^2 * Q (g*h) = Q g * Q h := by
  obtain ⟨k,γ,⟨U⟩,rfl⟩ := X.polar_axis hf h
  have hc := hk k k.property
  have he := ht U k.val 1
  have ha := A.phase_assoc g k.val (γ 1)
  rw [A.trivial_left hc,Circle.coe_one,one_pow,one_mul] at he
  rw [A.trivial_right hc,A.trivial_left hc,one_mul,one_mul] at ha
  rw [← ha,← mul_assoc,ht U,he,hm _ _ k.property]

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
