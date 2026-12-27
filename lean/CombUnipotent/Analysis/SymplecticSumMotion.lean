import CombUnipotent.Analysis.SymplecticSumBlocks
import CombUnipotent.Analysis.SchwartzReframe

/-! # Derivation of the Heisenberg motion from the defining block action -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Heisenberg ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}

namespace OrthogonalSum
open CompactFrame

variable {l m n : ℕ} (A : Kernel.Orth l m n)

variable (d : OrthogonalSum D Q R) [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
  [FiniteDimensional ℂ Z] [FiniteDimensional ℂ W]
  (a : P.IsHoweDual Q) (b : R.IsHoweDual P) (c : D.IsHoweDual P)

variable (F : Adapted (P.howeSpace Q a) l) (J : Adapted (R.howeSpace P b) m)
  (K : Adapted (D.howeSpace P c) n)


variable (k : CompactFrame.K n)
  {G H L Z' : Type*} [Group G] [Group H] [Group L] [Group Z']
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Z']
  {B : Oscillator (H × G) l} {C : Oscillator (Z' × H) m} {O : Oscillator (L × H) n}
  {p : H → P.realGroup} {q : G → Q.realGroup} {r : Z' → R.realGroup} {s : L → D.realGroup}

def rotate (k : CompactFrame.K n) := (oscillator n).atPoint k

omit [FiniteDimensional ℂ X] in
theorem changed (hO : Implements K s p O) (u : L) (h : H) (x : Phase n) (t : ℝ) :
    ((Kernel.change (rotate k) O).atPoint (u,h)).sym (point x t) =
      point ((U k).symm (K.act (pair c (s u) (p h)) (U k x))) t := by
  let T := (oscillator n).atPoint k
  change T.sym.symm ((O.atPoint (u,h)).sym (T.sym (point x t))) = _
  apply T.sym.injective
  rw [T.sym.apply_symm_apply]
  unfold T
  rw [oscillator_point,oscillator_point,hO,(U k).apply_symm_apply]

theorem motion (hk : Aligned A d a b c F J K k)
    (hB : Implements F p q B) (hC : Implements J r p C) (hO : Implements K s p O)
    {u : L} {g : G} {y : Z'} (hd : d.Diagonal (s u) (q g) (r y)) (h : H) :
    Kernel.Motion A ((Kernel.change (rotate k) O).atPoint (u,h))
      (B.atPoint (h,g)) (C.atPoint (y,h)) := by
  constructor
  · intro w
    obtain ⟨x,t,rfl⟩ := point_surj w
    rw [changed c K k hO,first_point,first_point,hB]
    exact congrArg (fun v ↦ point v t) (parts A d a b c F J K k hd (p h) x hk).1
  · intro w
    obtain ⟨x,t,rfl⟩ := point_surj w
    rw [changed c K k hO,last_point,last_point,hC]
    exact congrArg (fun v ↦ point v 0) (parts A d a b c F J K k hd (p h) x hk).2

end OrthogonalSum
end BMSZ.Analysis.Symplectic
