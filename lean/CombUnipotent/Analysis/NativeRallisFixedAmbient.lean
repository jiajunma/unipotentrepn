import CombUnipotent.Analysis.NativeRallisFixedFamily

/-! # The full split signature and a second block system on the same group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

namespace Fixed
variable (Z : Fixed s xs q A U R)

include Z in
theorem large : Large s xs.sum R.sig := by
  have h := (Z.doubled Z.index).d.signature
  have hl : R.sig.p = splitRank s xs.sum := by
    rw [h.left,Z.left,← Z.rank,Signature.dim]
    omega
  have hr : R.sig.q = splitRank s xs.sum := by
    rw [h.right,Z.right,← Z.rank,Signature.dim]
    omega
  have hn : R.sig.kind ≠ .B := by
    intro he
    have hp := dim_parity R.sig
    simp [Signature.dim,he,hl,hr] at hp
    omega
  refine ⟨?_,hl,hr⟩
  rcases h.kinds with ⟨ha,hb,_⟩|⟨ha,_⟩
  · have he := ha.resolve_left hn
    unfold ActualExtension.orth at hb
    rw [Z.src] at hb
    cases s <;> simp [he,Positive.source,Kind.dual] at hb ⊢
  rw [ha,Z.src] at hn ⊢
  cases s <;> simp [Positive.source,Kind.dual] at hn ⊢

abbrev refFirst := standardGroup (start Z.aux)
abbrev refSecond := standardGroup (finish Z.aux)

def reference : Block.System Z.refFirst Z.refSecond R :=
  Classical.choice (blocks Z.aux (Z.family.phase Z.index).large Z.large)

def chart : Z.family.Coordinates Z.index :=
  ⟨NativeCoordinates.standard A,NativeCoordinates.standard U,
    Classical.choice (NativeDecomposition.exists_decomposition (Z.split Z.index)),
    (Z.split Z.index).target⟩

end Fixed
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
