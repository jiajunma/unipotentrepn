import CombUnipotent.Symmetric.MarkedTopChartModels
import CombUnipotent.Symmetric.MarkedTopChartTransfer

/-! # Simple topological families on the two unitary sheets -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory FiniteIrrep Standard Standard.UnitaryBlocks BMSZ.UnitaryFock Covariant Covariant.Signature

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n}

section Plain

variable {g : GroupLabel} {C : Basis (Fin n) ℂ (V g)}
  (f : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false)
  (a : S n) (w : Fin n → ℤ) {A : Set (Action (Sheet.Lines C))}
  (h : ClassConditions A)

abbrev plainTopFamilies : Type 1 :=
  letI := (f.plainEquiv hg).isMulCommutative.mp inferInstance
  {P // TopFamily C (fun v : x.motions true ↦ (f.plainEquiv hg) (ray v))
    (tensorFactor C (Sheet.linear g) a)
    (matrixShift (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) 1 1 h P}

def plainTopForget :
    plainTopFamilies f hg a w h ≃ plainClassFamilies f hg a w :=
  letI := (f.plainEquiv hg).isMulCommutative.mp inferInstance
  topFamilyEquiv C (fun v : x.motions true ↦ (f.plainEquiv hg) (ray v))
    (tensorFactor C (Sheet.linear g) a)
    (matrixShift (Sheet.linear g) (scalar g)
      (((x.circleGroup true).map (f.plainEquiv hg).toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) 1 1 h (plain_automatic f hg a w)

def plainTopEquiv : plainTopFamilies f hg a w h ≃
    x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a) :=
  (plainTopForget f hg a w h).trans (plainClassEquiv f hg a w)

theorem plainTopEquiv_action (P : plainTopFamilies f hg a w h) (ν : Fin n → ℤ)
    (Y : SimpleObject A) (hY : topClass Y = P.val ν) (y : x.torus true) (v : Y.val.V) :
    Y.val.act ((f.plainEquiv hg) y) v = (plainTopEquiv f hg a w h P).atWeight (arrange a ν) y • v := by
  letI := (f.plainEquiv hg).isMulCommutative.mp inferInstance
  change Y.val.act _ v =
    (plainClassEquiv f hg a w (plainTopForget f hg a w h P)).atWeight (arrange a ν) y • v
  rw [plainClassEquiv_apply]
  exact top_coordinate_action h (P.val ν) (f.plainEquiv hg) Y hY y v

theorem plainTopEquiv_symm (γ : x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a)) (ν : Fin n → ℤ) :
    let χ := ((γ.atWeight (arrange a ν)).comp (f.plainEquiv hg).symm.toMonoidHom)
    ∃ hc : Continuous χ, ((plainTopEquiv f hg a w h).symm γ).val ν =
      topClass (A := A) ⟨lineAction χ, h.lines χ hc, lineAction_simple χ⟩ := by
  letI := (f.plainEquiv hg).isMulCommutative.mp inferInstance
  let Γ := (plainClassEquiv f hg a w).symm γ
  let E := plainTopForget f hg a w h
  have hν := congrArg (fun Z : plainClassFamilies f hg a w ↦ Z.val ν)
    (E.apply_symm_apply Γ)
  exact top_coordinate_line h ((E.symm Γ).val ν) _
    (top_coordinate_read h _ (f.plainEquiv hg) _
      (hν.trans (plainClassEquiv_symm f hg a w γ ν)))

end Plain

section Cover

variable {s : BMSZ.Orbit.Signs} {C : Basis (Fin n) ℂ (V (true, s))}
  (f : x.UnitaryFrame (signatureSpace (true, s)) C)
  (a : S n) (w : Fin n → ℤ) {A : Set (Action (Sheet.Lines C))}
  (h : ClassConditions A)

abbrev coverTopFamilies : Type 1 :=
  letI := f.coverEquiv.isMulCommutative.mp inferInstance
  {P // TopFamily C (fun v : x.motions true ↦ f.coverEquiv (Det.up v))
    (tensorFactor C (Sheet.linear (true, s)) a)
    (matrixShift (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map f.coverEquiv.toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) (Sheet.flip C) (-1) h P}

def coverTopForget :
    coverTopFamilies f a w h ≃ coverClassFamilies f a w :=
  letI := f.coverEquiv.isMulCommutative.mp inferInstance
  topFamilyEquiv C (fun v : x.motions true ↦ f.coverEquiv (Det.up v))
    (tensorFactor C (Sheet.linear (true, s)) a)
    (matrixShift (Sheet.linear (true, s)) (scalar (true, s))
      ((x.circleCover.map f.coverEquiv.toMonoidHom).map
        (Sheet.Lines C).subtype) C a w) (Sheet.flip C) (-1) h (cover_automatic f a w)

def coverTopEquiv : coverTopFamilies f a w h ≃
    x.Genuine (x.baseWeight true f.signed.matchingSigns w a) :=
  (coverTopForget f a w h).trans (coverClassEquiv f a w)

theorem coverTopEquiv_action (P : coverTopFamilies f a w h) (ν : Fin n → ℤ)
    (Y : SimpleObject A) (hY : topClass Y = P.val ν) (y : x.detCover) (v : Y.val.V) :
    Y.val.act (f.coverEquiv y) v = (coverTopEquiv f a w h P).atWeight (arrange a ν) y • v := by
  letI := f.coverEquiv.isMulCommutative.mp inferInstance
  change Y.val.act _ v =
    (coverClassEquiv f a w (coverTopForget f a w h P)).atWeight (arrange a ν) y • v
  rw [coverClassEquiv_apply]
  exact top_coordinate_action h (P.val ν) f.coverEquiv Y hY y v

theorem coverTopEquiv_symm (γ : x.Genuine (x.baseWeight true f.signed.matchingSigns w a)) (ν : Fin n → ℤ) :
    let χ := ((γ.atWeight (arrange a ν)).comp f.coverEquiv.symm.toMonoidHom)
    ∃ hc : Continuous χ, ((coverTopEquiv f a w h).symm γ).val ν =
      topClass (A := A) ⟨lineAction χ, h.lines χ hc, lineAction_simple χ⟩ := by
  letI := f.coverEquiv.isMulCommutative.mp inferInstance
  let Γ := (coverClassEquiv f a w).symm γ
  let E := coverTopForget f a w h
  have hν := congrArg (fun Z : coverClassFamilies f a w ↦ Z.val ν)
    (E.apply_symm_apply Γ)
  exact top_coordinate_line h ((E.symm Γ).val ν) _
    (top_coordinate_read h _ f.coverEquiv _
      (hν.trans (coverClassEquiv_symm f a w γ ν)))

end Cover

end BMSZ.Counting.Symmetric.Marked.Cartan
