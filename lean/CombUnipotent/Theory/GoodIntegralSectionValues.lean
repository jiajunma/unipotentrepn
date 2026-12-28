import CombUnipotent.Theory.GoodIntegralScalarTests

/-! # Recovering a normalized scalar section from its values -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {l : E →L[ℂ] C(R.native.K,ℂ)} {f : E → U.G → ℂ}

def sectionOfValues (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (V : Values u.frame.native.large R.native.K.subtype F.ι l f)
    (π : R.G →* (E →L[ℂ] E)) (hπ : ∀ g x t, V.value (π g x) t = V.value x (t*g))
    (hv : Function.Injective V.value)
    (hc : ∀ t : u.frame.native.large, V.scalar t = (u.frame.native.char ψ) t)
    (hs : FullScalar l (u.frame.native.large.comap R.native.K.subtype)
      (Extension.restriction R.native.K.subtype (u.frame.native.char ψ))
      (Extension.smooth {d | Direction d})) :
    ScalarSection u ψ ⟨E,π⟩ where
  compact := l
  inj x y e := by
    apply hv
    funext g
    obtain ⟨p,b,hg⟩ := u.frame.native.decompose g
    change l x = l y at e
    rw [hg,V.left _ p.prop,V.left _ p.prop,V.compact,V.compact,e]
  full := hs
  formula x t b := by
    change l (π _ x) 1 = _ * l x b
    rw [← V.compact,hπ,map_one,one_mul,V.left _ t.prop,hc,V.compact]

end Directional

end BMSZ.Theory.GoodIntegral
