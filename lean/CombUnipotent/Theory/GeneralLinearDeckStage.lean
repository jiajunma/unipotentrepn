import CombUnipotent.Theory.ClassPosition
import CombUnipotent.Theory.GeneralLinearUnitary

/-! # The residual deck involution in the fixed coordinates of a metaplectic packet -/

noncomputable section

namespace BMSZ.Theory.MetaplecticLevi
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate
open Analysis.SectionTen.InductionStep Analysis.Symplectic.Two UnitaryLift
open GoodUnitary (Slots)

section Kernel
variable {A : ClassicalGroup} (d : A.CoverData) (hm : A.sig.kind = .M)

include d hm

/-- The compact square root supplies the nonidentity kernel element even
when the residual symplectic rank is zero. -/
theorem unique_deck : ∃! g : A.G, A.native.defining.data.rep g = 1 ∧ g ≠ 1 := by
  let m := (d.square hm).some
  let t : CompactLine.cover A.native.defining.space :=
    ⟨(1,-1),A.native.defining.space.compactGroup.one_mem,by simp [CompactLine.positive_one]⟩
  let z := m.equiv.symm t
  have he : A.native.defining.data.rep z.val = 1 := by
    unfold z
    rw [← m.over,m.equiv.apply_symm_apply]
  have hn : z.val ≠ 1 := by
    intro h
    have hz : m.equiv.symm t = 1 := Subtype.ext h
    have ht : t = 1 := by rw [← m.equiv.apply_symm_apply t,hz,map_one]
    have absurd : (-1 : ℂ) = 1 := congrArg (fun x ↦ x.val.2.val) ht
    norm_num at absurd
  refine ⟨z.val,⟨he,hn⟩,?_⟩
  rintro g ⟨hg,hg'⟩
  let a := d.standard.line
  exact a.deck_eq hm hg he ((a.deck hm hg hg').trans (a.deck hm he hn).symm)

def stageDeck : A.G := (unique_deck d hm).exists.choose

theorem stageDeck_kernel : A.native.defining.data.rep (stageDeck d hm) = 1 :=
  (unique_deck d hm).exists.choose_spec.1

theorem stageDeck_ne : stageDeck d hm ≠ 1 :=
  (unique_deck d hm).exists.choose_spec.2

theorem stageDeck_square : stageDeck d hm * stageDeck d hm = 1 :=
  d.standard.line.involution hm (stageDeck_kernel d hm)

theorem stageDeck_central (g : A.G) : Commute (stageDeck d hm) g :=
  d.standard.line.central hm (stageDeck_kernel d hm) g

end Kernel

variable {T : Tower} {C : Charts T} {S R : Stage} {z : Signs}
  (u : Position C S .M z) (d : S.toClassicalGroup.CoverData)

include u d

def residual : T.G .M z := u.group (stageDeck d u.kind)

theorem residual_ne : residual u d ≠ 1 := by
  intro h
  exact stageDeck_ne d u.kind (u.group.injective (h.trans (map_one _).symm))

theorem residual_square : residual u d * residual u d = 1 := by
  rw [residual,← map_mul,stageDeck_square,map_one]

theorem residual_central (g : T.G .M z) : Commute (residual u d) g := by
  obtain ⟨g,rfl⟩ := u.group.surjective g
  exact (stageDeck_central d u.kind g).map u.group

/-- Erasing the predicted cycle leaves the deck element unchanged. -/
theorem residual_fixed (v : Position C R .M z) (e : R.toClassicalGroup.CoverData)
    (h : S.rows = R.rows) : residual u d = residual v e := by
  have hb := C.fixed u.valid v.valid h (u.kind.trans v.kind.symm) (u.sign.trans v.sign.symm)
  have same (S R : Stage) (h : S = R) (u : Position C S .M z) (v : Position C R .M z)
      (d : S.toClassicalGroup.CoverData) (e : R.toClassicalGroup.CoverData) :
      residual u d = residual v e := by
    subst R
    rfl
  exact same (background S) (background R) hb ⟨u.valid,u.kind,u.sign⟩
    ⟨v.valid,v.kind,v.sign⟩ d e

/-- Every residual special class in this packet is genuine with respect
to one and the same central element. -/
theorem residual_genuine {a : T.A} (ha : C.Belongs S.rows .M z a)
    (y : (T.rep .M z a).V) : (T.rep .M z a).act (residual u d) y = -y := by
  obtain ⟨R,X,he,hk,hz,hp,hs⟩ := ha
  let v : Position C R .M z := ⟨hp.choose,hk,hz⟩
  have hb := C.fixed u.valid v.valid he.symm (u.kind.trans hk.symm) (u.sign.trans hz.symm)
  have e : R.toClassicalGroup.CoverData := by
    change (background R).toClassicalGroup.CoverData
    rw [← hb]
    exact d
  obtain ⟨_,f,hf⟩ := v.presents.mp hp
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [residual_fixed u d v e he.symm,residual,← hf,
    hs.genuine hk _ (stageDeck_kernel e hk) (stageDeck_ne e hk),map_neg]

end BMSZ.Theory.MetaplecticLevi
