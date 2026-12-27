import CombUnipotent.Analysis.IntegralFockScalar

/-! # Reassembling the oscillator from the two individual actions -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Kernel Topology

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {l : ℕ}

namespace Oscillator

variable (P : Oscillator G l) (Q : Oscillator H l) [LocallyCompactSpace G]

theorem joint_strong : Continuous (fun t : Model l × G ↦ (P.atPoint t.2).op t.1) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨B,hB,h⟩ := exists_compact_mem_nhds p.2
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have hc := Symplectic.joint (fun g : B ↦ (P.atPoint g).op.toContinuousLinearMap)
    (fun u ↦ (P.strong u).comp continuous_subtypeVal)
  refine ContinuousOn.continuousAt (s := Prod.snd ⁻¹' B) ?_ (continuous_snd.continuousAt h)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hc.comp ((continuous_fst.comp continuous_subtypeVal).prodMk
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk fun b ↦ b.property))

def product (h : ∀ g k u, (Q.atPoint k).op ((P.atPoint g).op u) =
    (P.atPoint g).op ((Q.atPoint k).op u)) : Oscillator (G × H) l where
  atPoint a := (Q.atPoint a.2).trans (P.atPoint a.1)
  one u := (congrArg (P.atPoint 1).op (Q.one _)).trans (P.one _)
  mul a b u := by
    change (P.atPoint (a.1*b.1)).op ((Q.atPoint (a.2*b.2)).op u) = (P.atPoint a.1).op
      ((Q.atPoint a.2).op ((P.atPoint b.1).op ((Q.atPoint b.2).op u)))
    rw [P.mul,Q.mul,h]
  strong u := P.joint_strong.comp (((Q.strong u).comp continuous_snd).prodMk continuous_fst)

end Oscillator

namespace Canonical.Action.Split

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H]
  [LocallyCompactSpace H] {A : Canonical.Action G l} {B : Canonical.Action H l}
  (u : A.Split) (v : B.Split)
  {K : Subgroup G} (hd : Determines K)
  (hk : ∀ g ∈ K, (A.lift g).UnitaryFrame)
  (h : ∀ g y x, (B.lift y).sym ((A.lift g).sym x) = (A.lift g).sym ((B.lift y).sym x))

include hd hk h in
theorem commute (g : G) (y : H) (x : Model l) :
    (v.oscillator.atPoint y).op ((u.oscillator.atPoint g).op x) =
      (u.oscillator.atPoint g).op ((v.oscillator.atPoint y).op x) := by
  rw [v.op,u.op,u.op,v.op,map_smul,map_smul,
    A.commute _ (fun g' ↦ h g' y) K hd hk (B.pos y),smul_comm]

end Canonical.Action.Split
end BMSZ.Analysis.Heisenberg
