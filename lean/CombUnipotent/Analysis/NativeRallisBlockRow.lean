import CombUnipotent.Analysis.NativeRallisFixedFamily
import CombUnipotent.Analysis.NativeRallisBlockComplement

/-! # A single orthogonal block diagram without a theta-lift range restriction -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

/-- Only the defining spaces, block maps and cover normalizations are
needed in the doubling integral. The auxiliary pair fixes these signs.
There is no condition on the dimension of its auxiliary group. -/
structure BlockRow (A U R : ClassicalGroup) (s : Kind) where
  S : ClassicalGroup
  kind : S.sig.kind = s
  l : ℕ
  m : ℕ
  n : ℕ
  d : Diagram S A U R l m n
  phase : d.Phases
  j : A.G →* R.G
  ι : U.G →* R.G
  cont : Continuous ι
  left : d.j = j
  right : d.ι = ι

/-- Forget the additional data of a lift family, retaining these
exact maps, polarizations and normalizations. -/
def Family.toBlockRow (F : Family A U R s xs q) (i : Cases s xs) : BlockRow A U R s :=
  ⟨F.S i,F.kind i,F.l i,F.m i,F.n i,F.d i,F.phase i,F.j,F.ι,F.cont,F.left i,F.right i⟩

theorem Family.toBlockRow_maps (F : Family A U R s xs q) (i : Cases s xs) :
    (F.toBlockRow i).d = F.d i ∧ (F.toBlockRow i).j = F.j ∧ (F.toBlockRow i).ι = F.ι :=
  ⟨rfl,rfl,rfl⟩

namespace BlockRow

def auxiliary (s : Kind) : Signature :=
  ⟨s,if s = .B then 1 else 0,0,by cases s <;> simp [Valid]⟩

theorem exists_row (b : Block.System A U R) (h : A.sig.kind = U.sig.kind) :
    ∃ F : BlockRow A U R A.sig.kind.dual,
      F.j = b.j ∧ F.ι = b.ι ∧ F.d.space = b.space := by
  let t := auxiliary A.sig.kind.dual
  have he : A.sig.kind = (standardGroup t).sig.kind.dual := by
    rw [standardGroup_sig]
    change _ = A.sig.kind.dual.dual
    cases A.sig.kind <;> rfl
  obtain ⟨l,m,n,d,hj,hi,hd,p⟩ :=
    b.standard (standardGroup_cover t) he (h.symm.trans he)
  exact ⟨⟨standardGroup t,by rw [standardGroup_sig]; rfl,l,m,n,d,OscillatorChoice.phases p,
    b.j,b.ι,b.cont_ι,hj,hi⟩,rfl,rfl,hd⟩

end BlockRow

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
