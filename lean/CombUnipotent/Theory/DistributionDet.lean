import CombUnipotent.Theory.DistributionBlock
import CombUnipotent.Theory.InductionSingle

/-! # Derive the determinant identity from smooth twisting and full group characters -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open GoodTower (twist)
open UnitaryLift (ShortExact)
open CharacterSpace

namespace Langlands
variable {D : LocalData} [hClifford : Fact (LocalData.CliffordOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {G : Type} [Group G] {I : Type}

variable {u : AmbientInduction D C h z L}
    {p : Sheet D (C.Unip xs s z)} {r : Sheet D (C.Residual xs s z)}

/-- Ordinary determinant twisting on the full group. The two
comparisons are isomorphisms of smooth actions, with no reference
to composition factors or a preferred orientation. -/
structure DetModels (u : AmbientInduction D C h z L)
    (p : Sheet D (C.Unip xs s z)) (r : Sheet D (C.Residual xs s z)) where
  t : FullTrace T s z
  hx : t.X ∈ D.characters (T.G s z)
  atlas : Paper.Atlas T s z t.X.cw
  δ : T.G s z →* ℂ
  closed : ∀ Y ∈ t.X.cw, twist δ Y ∈ t.X.cw
  basis : ∀ a : C.Unip xs s z, Action.Match (twist δ (T.rep s z a.val))
    (T.rep s z (p.system.det a).val)
  induced : ∀ x v, Action.Match (twist δ (T.rep s z (u.ind (x,v))))
    (T.rep s z (u.ind (x,r.system.det v)))

namespace DetModels
variable (d : DetModels u p r)

def ψ : CharacterCoordinates T s z (C.Unip xs s z) :=
  d.t.twistCoordinates (d.t.packet d.atlas C xs) d.hx d.δ d.closed

theorem det_basis (a i : C.Unip xs s z) :
    d.ψ.read (T.rep s z a.val) (p.system.det i) = if a = i then 1 else 0 := by
  rw [ψ,d.t.twisted_read d.atlas d.hx d.δ d.closed a.property.irr.1
    (p.system.det a).property.irr.1 (d.basis a),d.t.on_basis]
  simp [p.system.det_involutive.injective.eq_iff]

def identity (k : u.Tested) : DeterminantIdentity u p r where
  χ := d.t.χ d.hx d.atlas C xs
  basis := d.t.on_basis d.atlas d.hx
  induce x v i := by
    have e := u.series k (x,v)
    have h := d.t.twisted_read d.atlas d.hx d.δ d.closed
      (u.cw _) (u.cw _) (d.induced x v) (p.system.det i)
    have j := d.ψ.coefficient e (d.ψ.cw (u.cw _)) _ i (fun a ↦ d.det_basis a i)
    have l := (d.t.χ d.hx d.atlas C xs).coefficient e
      ((d.t.χ d.hx d.atlas C xs).cw (u.cw _)) i i (fun a ↦ d.t.on_basis d.atlas d.hx a i)
    exact h.symm.trans (j.trans l.symm)

include d in
theorem twist_multiplicities (k : u.Tested) (x : L.model.U) (v : C.Residual xs s z) :
    u.multiplicity k (x,r.system.det v) =
      PacketWeight.push p.system.det (u.multiplicity k (x,v)) :=
  (d.identity k).twist k x v

end DetModels
end Langlands

end BMSZ.Theory
