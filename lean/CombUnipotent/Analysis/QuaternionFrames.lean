import CombUnipotent.Analysis.QuaternionFramesRotation
import CombUnipotent.Analysis.PrincipalWittConcrete

/-! # The common Cartan chart of the two quaternionic planes -/

noncomputable section
namespace BMSZ.Analysis.QuaternionFrames
open Heisenberg Principal.Model.QMat
open QuaternionAxes (V axis)

abbrev Pair := Sp × Ostar
abbrev Compact := K .symplectic × K .orthogonal

def incl (k : Compact) : Pair := (k.1,k.2)
def radial (t r : ℝ) : Pair := (sp.a t,orth.a r)

theorem decomposition (g : Pair) :
    ∃ k j : Compact, g = incl k * radial (sp.radial g.1) (orth.radial g.2) * incl j := by
  obtain ⟨k,l,h⟩ := kak .symplectic g.1
  obtain ⟨u,v,e⟩ := kak .orthogonal g.2
  exact ⟨(k,u),(l,v),Prod.ext h e⟩

variable (W : Oscillator Pair 8) (turn : Implementer 8)

def rot (k : Compact × Bool) : Implementer 8 :=
  if k.2 then (W.atPoint (incl k.1)).trans turn else W.atPoint (incl k.1)

theorem rot_unitary (hu : turn.UnitaryFrame)
    (hk : ∀ k, (W.atPoint (incl k)).UnitaryFrame) (k : Compact × Bool) :
    (rot W turn k).UnitaryFrame := by
  unfold rot
  split
  · exact (hk _).trans hu
  · exact hk _

theorem rot_continuous
    (hc : Continuous fun p : Model 8 × Compact ↦ (W.atPoint (incl p.2)).op p.1) :
    Continuous fun p : Model 8 × (Compact × Bool) ↦ (rot W turn p.2).op p.1 := by
  have h : Continuous fun p : Model 8 × (Compact × Bool) ↦
      (W.atPoint (incl p.2.1)).op p.1 :=
    hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hb : IsClopen {p : Model 8 × (Compact × Bool) | p.2.2 = true} :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_snd.comp continuous_snd)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases he : p.2.2 = true
  · apply (turn.op.continuous.comp h).continuousAt.congr
    filter_upwards [hb.2.mem_nhds (x := p) he] with q hq
    change q.2.2 = true at hq
    rw [rot,ite_eq_left hq]
    rfl
  · apply h.continuousAt.congr
    filter_upwards [hb.1.isOpen_compl.mem_nhds (x := p) he] with q hq
    change ¬q.2.2 = true at hq
    rw [rot,ite_eq_right hq]

variable
    (hturn : ∀ (q p : V) (z : ℝ), turn.sym (axis q p z) = axis (q.1,p.2) (p.1,-q.2) z)
    (hu : turn.UnitaryFrame)
    (hmul : ∀ g h x, (W.atPoint (g*h)).sym x = (W.atPoint g).sym ((W.atPoint h).sym x))
    (hk : ∀ k, (W.atPoint (incl k)).UnitaryFrame)
    (hc : Continuous fun p : Model 8 × Compact ↦ (W.atPoint (incl p.2)).op p.1)
    (ha : ∀ t r, (W.atPoint (radial t r)).sym = diagonal (weights t r))

include hturn hmul ha in
theorem split (g : Pair) :
    ∃ k j, ∀ h, (rot W turn j).sym ((W.atPoint g).sym h) =
      diagonal (fun i ↦ |weights (sp.radial g.1) (orth.radial g.2) i|) ((rot W turn k).sym h) := by
  obtain ⟨k,j,hg⟩ := decomposition g
  let t := sp.radial g.1
  let r := orth.radial g.2
  refine ⟨(j,decide (r < t)),(k⁻¹,decide (r < t)),fun h ↦ ?_⟩
  have he : (incl k⁻¹) * g = radial t r * incl j := by
    change (incl k)⁻¹ * g = _
    conv_lhs => rhs; rw [hg]
    rw [← mul_assoc,inv_mul_cancel_left]
  have hs := switch turn hturn (sp.radial_nonneg g.1) (orth.radial_nonneg g.2)
    ((W.atPoint (incl j)).sym h)
  have hz : (W.atPoint (incl k⁻¹)).sym ((W.atPoint g).sym h) =
      diagonal (weights t r) ((W.atPoint (incl j)).sym h) := by
    rw [← hmul,he,hmul,ha]
  change (if r < t then _ else _) = _ at hs
  by_cases hr : r < t
  · simp only [rot,decide_eq_true hr,↓reduceIte,Implementer.trans,MulEquiv.trans_apply,hz]
    exact (ite_eq_left hr).symm.trans (hs.trans (by rw [ite_eq_left hr]))
  · simp only [rot,decide_eq_false hr,Bool.false_eq_true,↓reduceIte,hz]
    exact (ite_eq_right hr).symm.trans (hs.trans (by rw [ite_eq_right hr]))

/-- A finite enlargement of the compact product covers both chambers. -/
def frames : Oscillator.CartanFrames (Compact × Bool) W 2 0 0
    (spCoord.coord ∘ Prod.fst) (orthCoord.coord ∘ Prod.snd) where
  rot := rot W turn
  continuous := rot_continuous W turn hc
  unitary := rot_unitary W turn hu hk
  frames g := by
    obtain ⟨a,b,⟨sa⟩,⟨sb⟩,⟨m⟩⟩ := matching (spCoord.coord g.1) (orthCoord.coord g.2)
    obtain ⟨k,j,h⟩ := split W turn hturn hmul ha g
    exact ⟨⟨a,b,_,sa,sb,m,k,j,h⟩⟩

end BMSZ.Analysis.QuaternionFrames
