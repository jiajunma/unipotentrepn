import CombUnipotent.Theory.ParabolicTraceHaar

/-! # The Levi homomorphism of the geometric parabolic -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

namespace Factors
variable (d : Factors p)
theorem pair_mul (l r : M) (n t : p.N) :
    d.pair (l,n) * d.pair (r,t) =
    d.pair (l*r,⟨_,d.normal r n⟩*t) := by
  apply Subtype.ext
  change p.embed l * n.val * (p.embed r * t.val) = p.embed (l*r) *
    ((p.embed r)⁻¹ * n.val * p.embed r * t.val)
  rw [map_mul]
  group

variable [IsTopologicalGroup M] [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

def leviPart (a : d.P) := (d.homeo.symm a).1

theorem levi_pair (m : M) (n : p.N) : d.leviPart (d.pair (m,n)) = m :=
  congrArg Prod.fst (d.homeo.symm_apply_apply (m,n))


def levi : d.P →* M where
  toFun := d.leviPart
  map_one' := by
    have e : d.pair (1,1) = 1 := by ext; simp [pair]
    rw [← e,d.levi_pair]
  map_mul' a b := by
    have hs : Function.Surjective d.pair := d.unique.2
    obtain ⟨⟨l,n⟩,rfl⟩ := hs a
    obtain ⟨⟨r,t⟩,rfl⟩ := hs b
    rw [d.pair_mul,d.levi_pair,d.levi_pair,d.levi_pair]

theorem levi_continuous : Continuous d.levi :=
  continuous_fst.comp d.homeo.symm.continuous

theorem project (m : M) (n : p.N) : d.levi (d.pair (m,n)) = m :=
  d.levi_pair m n

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
