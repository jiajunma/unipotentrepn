import CombUnipotent.AC.HomBlockParts
import CombUnipotent.AC.HomCompactMatrix

/-! # The determinant cover over the complexified compact blocks -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open Theory.Paper.JAMS.PolarPath
open scoped ComplexConjugate

variable {g : GroupLabel} {n : ℕ}

/-- The phase is one in the ordinary case. On the determinant cover its
square is the determinant on both signed blocks together. -/
def blockCover (g : GroupLabel) : Subgroup (blocks (positive g) × ℂˣ) :=
  let z := MonoidHom.snd (blocks (positive g)) ℂˣ
  let d := (detPlus g * detMinus g).comp (MonoidHom.fst _ ℂˣ)
  if g.1 then (z ^ 2).eqLocus d else z.eqLocus 1

def sheet (g : GroupLabel) : blockCover g →* ℂˣ :=
  (MonoidHom.snd _ _).comp (blockCover g).subtype

def base (g : GroupLabel) : blockCover g →* blocks (positive g) :=
  (MonoidHom.fst _ _).comp (blockCover g).subtype

theorem covered_sheet (p : blockCover g) (h : g.1 = true) :
    sheet g p ^ 2 = detPlus g (base g p) * detMinus g (base g p) := by
  have hp := p.property
  unfold blockCover at hp
  simp only [h,ite_true] at hp
  exact hp

theorem plain_sheet (p : blockCover g) (h : g.1 = false) : sheet g p = 1 := by
  have hp := p.property
  unfold blockCover at hp
  simp only [h,Bool.false_eq_true,ite_false] at hp
  exact hp

def realMatrix (g : GroupLabel) : compactPart g →* blocks (positive g) where
  toFun k := ⟨k.val.1,compact_blocks k,compact_blocks k⁻¹⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem real_sheet (k : compactPart g) : (realMatrix g k,k.val.2) ∈ blockCover g := by
  have hp := phase_eq (includeCompact g k)
  unfold Phase at hp
  unfold blockCover
  cases hg : g.1
  · simp only [hg,Bool.false_eq_true,ite_false] at hp ⊢
    change k.val.2 = 1
    exact Units.ext hp
  · simp only [hg,ite_true] at hp ⊢
    change k.val.2 ^ 2 = detPlus g (realMatrix g k) * detMinus g (realMatrix g k)
    apply Units.ext
    exact hp.trans (full_det (realMatrix g k))

def complexify (g : GroupLabel) : compactPart g →* blockCover g where
  toFun k := ⟨_,real_sheet k⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem real_entry (e : Fin n ≃ Axis g) (k : compactPart g) (i j : Fin n) :
    direct _ (compactMatrix e k) i j =
      direct _ (base g (complexify g k)) (e i) (e j) := rfl

end BMSZ.AC.TypeA.HomCompact
