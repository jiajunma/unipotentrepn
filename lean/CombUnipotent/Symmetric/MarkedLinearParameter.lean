import CombUnipotent.Symmetric.MarkedTriple
import CombUnipotent.Symmetric.MarkedQuotient
import CombUnipotent.Symmetric.MarkedLinearExistence
import CombUnipotent.Symmetric.MarkedMatchNumbering
import CombUnipotent.Symmetric.MarkedCrossRule

/-! # Real and quaternionic triples with a full family of ordinary characters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Roots

variable {n : ℕ} {q : Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The auxiliary signs on the frame have no effect. The invariant uses the signs
of the family at the central translate. The constant predicate is on imaginary pairs. -/
structure LinearParameter (X : LinearData q W) (κ : Prop) (w : Fin n → ℤ) where
  x : Marked n
  B : Basis (Fin n) ℂ W
  frame : x.LinearFrame X B
  family : x.Numbered false (fun _ _ ↦ κ) w

variable {X : LinearData q W} {κ : Prop} {w : Fin n → ℤ} (P Q : LinearParameter X κ w)

def LinearParameter.triple : Triple n X.group.subtype where
  B := P.B
  order := P.family.1
  χ ν := (P.family.2.atWeight (arrange P.family.1 ν)).comp P.frame.linearEquiv.symm.toMonoidHom

theorem LinearParameter.character (ν : Fin n → ℤ) (z : P.x.torus false) :
    P.triple.χ ν (P.frame.linearEquiv z) = P.family.2.atWeight (arrange P.family.1 ν) z := by
  change P.family.2.atWeight _ (P.frame.linearEquiv.symm (P.frame.linearEquiv z)) = _
  rw [MulEquiv.symm_apply_apply]

def LinearParameter.marking : Marked n :=
  P.family.2.marking (arrange P.family.1 (centralIndex w))

def LinearParameter.tag : Marked n := P.family.1 • P.marking

theorem LinearParameter.tag_eq :
    P.tag = P.x.linearTag (fun _ _ ↦ κ) w P.family := rfl

theorem LinearParameter.agrees_iff {σ : S n} {g : X.group}
    (hg : Frame.Carries P.B Q.B σ g.val) (ho : Q.family.1 * σ = P.family.1) :
    P.triple.Agrees Q.triple g ↔ σ • P.marking = Q.marking := by
  have hp : P.x.Matches Q.x σ := P.frame.intertwine Q.frame (g := g) hg
  have hc : P.x.SameCompact false P.family.1 σ (fun _ _ ↦ κ) (fun _ _ ↦ κ) :=
    fun _ _ _ ↦ Iff.rfl
  rw [P.triple.agrees_iff Q.triple P.frame.linearEquiv Q.frame.linearEquiv
    (hp.relabel false) (P.frame.conjugate Q.frame (g := g) hg hp)]
  refine Iff.trans ?_ (hp.linear_iff ho hc P.family.2 Q.family.2)
  constructor
  · exact fun h ν z ↦ (P.character ν z).symm.trans
      ((h ν z).trans (Q.character ν (hp.relabel false z)))
  · exact fun h ν z ↦ (P.character ν z).trans
      ((h ν z).trans (Q.character ν (hp.relabel false z)).symm)

theorem LinearParameter.conjugate_iff : P.triple.Conjugate Q.triple ↔ P.tag = Q.tag := by
  rw [P.triple.conjugate_iff Q.triple Q.frame.separates]
  constructor
  · rintro ⟨σ, g, hg, ho, hχ⟩
    have hm := (P.agrees_iff Q (g := g) hg ho).mp hχ
    change Q.family.1 * σ = P.family.1 at ho
    rw [tag, tag, ← ho, mul_smul, hm]
  · intro ht
    let σ := Q.family.1⁻¹ * P.family.1
    have ho : Q.family.1 * σ = P.family.1 := mul_inv_cancel_left _ _
    have hm : σ • P.marking = Q.marking := by
      rw [show σ = Q.family.1⁻¹ * P.family.1 from rfl, mul_smul, ← tag, ht, tag, inv_smul_smul]
    have hp : P.x.Matches Q.x σ := ((P.marking.move_iff Q.marking σ).mp hm).1
    obtain ⟨g, hg⟩ := (linear_transport_iff P.frame Q.frame σ).mpr hp
    exact ⟨σ, g, hg, ho, (P.agrees_iff Q (g := g) hg ho).mpr hm⟩

end BMSZ.Counting.Symmetric.Marked
