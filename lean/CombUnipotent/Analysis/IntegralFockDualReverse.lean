import CombUnipotent.Analysis.IntegralFockDualAxis

/-! # Lifting the real Cartan reversals to the oscillator -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open ClassicalSpace

variable {V W G H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l}
  {σ : G →* P.realGroup} {η : H →* Q.realGroup}
  {Ω : Heisenberg.Oscillator (G × H) l}
  {γ : ℝ → G} {δ : ℝ → H}
  (hA : Symplectic.Implements D σ η Ω)


theorem compact_L {M : Type*} [Group M] {C : ClassicalSpace E}
    (pr : M →* C.realGroup) {k : M} (h : (pr k).val.toLinearMap = C.L) :
    (pr k).val ∈ C.compactGroup := by
  refine ⟨(pr k).prop,fun x ↦ ?_⟩
  symm
  change (pr k).val.toLinearMap (C.L x) = C.L ((pr k).val.toLinearMap x)
  rw [h]

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T1Space G] [T1Space H]
  [Finite σ.ker] [Finite η.ker]

def sourceReflection (hA : Symplectic.Implements D σ η Ω) (Y : Axis η δ)
    {k : H} (hk : (η k).val.toLinearMap = Q.L) : (sourceLine hA Y).Reflection where
  law s t := by
    change pair hd 1 (η (δ (s+t))) = pair hd 1 (η (δ s)) * pair hd 1 (η (δ t))
    rw [Y.add,map_mul,← pair_mul,one_mul]
  reverse t f := by
    ext x
    change (η (δ t)).val (Q.L (f (P.L x))) = Q.L ((η (δ (-t))).val (f (P.L x)))
    exact Y.reverse t _
  flip := Ω.atPoint (1,k)
  compact := compact_unitary D (pair hd 1 (η k))
    (P.howeAction_mem_compactGroup Q hd P.compactGroup.one_mem (compact_L η hk))
    _ (by simpa only [map_one] using hA (1,k))
  conjugate t u := by
    change (Ω.atPoint (1,k)).op ((Ω.atPoint (1,δ t)).op u) =
      (Ω.atPoint (1,δ (-t))).op ((Ω.atPoint (1,k)).op u)
    rw [← Ω.mul,← Ω.mul]
    simp [Y.conjugate hk]

def targetReflection (hA : Symplectic.Implements D σ η Ω) (Y : Axis σ γ)
    {k : G} (hk : (σ k).val.toLinearMap = P.L) : (targetLine hA Y).Reflection where
  law s t := by
    change pair hd (σ (γ (s+t))) 1 = pair hd (σ (γ s)) 1 * pair hd (σ (γ t)) 1
    rw [Y.add,map_mul,← pair_mul,one_mul]
  reverse t f := by
    ext x
    change Q.L (f (P.L ((σ (γ t)).val.symm x))) =
      (Q.L (f ((σ (γ (-t))).val.symm (P.L x))))
    have hi (s : ℝ) : (σ (γ s)).val.symm = (σ (γ (-s))).val := by
      rw [Y.inverse,map_inv]; rfl
    rw [hi t,hi (-t),neg_neg,Y.reverse]
  flip := Ω.atPoint (k,1)
  compact := compact_unitary D (pair hd (σ k) 1)
    (P.howeAction_mem_compactGroup Q hd (compact_L σ hk) Q.compactGroup.one_mem)
    _ (by simpa only [map_one] using hA (k,1))
  conjugate t u := by
    change (Ω.atPoint (k,1)).op ((Ω.atPoint (γ t,1)).op u) =
      (Ω.atPoint (γ (-t),1)).op ((Ω.atPoint (k,1)).op u)
    rw [← Ω.mul,← Ω.mul]
    simp [Y.conjugate hk]

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
