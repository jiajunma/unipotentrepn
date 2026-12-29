import CombUnipotent.Analysis.NativeRallisFlagRange
import CombUnipotent.Analysis.NativeRallisFlagModulus

/-! # The full scalar model on the new flag -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

open Analysis.OpenCell.Induction Cutoff Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U B V : ClassicalGroup} {s : Kind} {xs ys : DualPart} {q r : Orbit.Signs}
  {F : Family A U R s xs q} {G : Family B V R s ys r}
  {i : Cases s xs} {j : Cases s ys}
  {u : F.Coordinates i} {v : G.Coordinates j}

namespace Move
variable (m : Move u v)

variable {ψ : v.frame.native.large →* ℂ} {L : Sections R}

set_option maxHeartbeats 900000 in
theorem range (hn : 0 < R.sig.dim) (S : ScalarSection v ψ L) :
    FullScalar ((shift m.k).comp S.compact) (u.frame.native.large.comap R.native.K.subtype)
      (Extension.restriction R.native.K.subtype (u.frame.native.char (m.pull ψ)))
      (Extension.smooth {d | Direction d}) := by
  refine shift_full m.k S.full ?_
  intro a b e
  have he : m.k.val * a.val = b.val * m.k.val := congrArg Subtype.val e
  refine ⟨m.mem he,fun ha hb ↦ ?_⟩
  let a' : u.frame.native.large := ⟨a.val,ha⟩
  let b' : v.frame.native.large := ⟨b.val,hb⟩
  have ha' : m.change a' = b' :=
    Subtype.ext (mul_right_cancel ((m.law a').symm.trans he))
  change u.frame.native.char (m.pull ψ) a' = v.frame.native.char ψ b'
  rw [m.char hn,ha']

set_option maxHeartbeats 900000 in
def sectionOn (hn : 0 < R.sig.dim) (S : ScalarSection v ψ L) :
    ScalarSection u (m.pull ψ) L where
  compact := (shift m.k).comp S.compact
  inj := (shift_injective m.k).comp S.inj
  full := m.range hn S
  formula x t b := by
    have e : (m.change t).val * R.native.K.subtype (m.k * b) =
        R.native.K.subtype m.k * (t.val * R.native.K.subtype b) := by
      rw [map_mul,← mul_assoc,← mul_assoc]
      exact congrArg (· * R.native.K.subtype b) (m.law t).symm
    have h := S.formula x (m.change t) (m.k * b)
    rw [e,map_mul L.τ] at h
    change S.compact (L.τ (t.val * R.native.K.subtype b) x) (m.k * 1) =
      u.frame.native.char (m.pull ψ) t * S.compact x (m.k * b)
    rw [mul_one,← S.translate,m.char hn]
    exact h

end Move

end BMSZ.Theory.SiegelSeed
