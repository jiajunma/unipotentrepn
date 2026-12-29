import CombUnipotent.Symmetric.MarkedTopChartRegular

/-! # Simple topological families on linear and unitary centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory FiniteIrrep Standard _root_.BMSZ.Counting.Symmetric.Marked.Frame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {W : Type} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W}

section Linear

variable {q : Bool} {X : LinearData q W} (f : x.LinearFrame X B)
  (a : S n) (w : Fin n → ℤ) {A : Set (Action (lineGroup B X.group.subtype))}
  (h : letI := matrixTopology B; ClassConditions A)

abbrev linearTopFamilies : Type 1 :=
  letI := matrixTopology B
  letI := f.linearEquiv.isMulCommutative.mp inferInstance
  {P // TopFamily B (fun v : x.motions false ↦ f.linearEquiv (ray v))
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) 1 1 h P}

def linearTopForget :
    linearTopFamilies f a w h ≃ linearClassFamilies f a w :=
  letI := matrixTopology B
  letI := f.linearEquiv.isMulCommutative.mp inferInstance
  topFamilyEquiv B (fun v : x.motions false ↦ f.linearEquiv (ray v))
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup false).map f.linearEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) 1 1 h (linear_automatic f a w)

def linearTopEquiv : linearTopFamilies f a w h ≃
    x.Ordinary false (x.baseWeight false (fun _ _ ↦ q = true) w a) :=
  (linearTopForget f a w h).trans (linearClassEquiv f a w)

theorem linearTopEquiv_action (P : linearTopFamilies f a w h) (ν : Fin n → ℤ)
    (Y : SimpleObject A) (hY : topClass Y = P.val ν) (y : x.torus false) (v : Y.val.V) :
    Y.val.act (f.linearEquiv y) v = (linearTopEquiv f a w h P).atWeight (arrange a ν) y • v := by
  letI := matrixTopology B
  letI := f.linearEquiv.isMulCommutative.mp inferInstance
  change Y.val.act _ v =
    (linearClassEquiv f a w (linearTopForget f a w h P)).atWeight (arrange a ν) y • v
  rw [linearClassEquiv_apply]
  exact top_coordinate_action h (P.val ν) f.linearEquiv Y hY y v

theorem linearTopEquiv_symm (γ : x.Ordinary false (x.baseWeight false (fun _ _ ↦ q = true) w a)) (ν : Fin n → ℤ) :
    letI := matrixTopology B
    let χ := ((γ.atWeight (arrange a ν)).comp f.linearEquiv.symm.toMonoidHom)
    ∃ hc : Continuous χ, ((linearTopEquiv f a w h).symm γ).val ν =
      topClass (A := A) ⟨lineAction χ, h.lines χ hc, lineAction_simple χ⟩ := by
  letI := matrixTopology B
  letI := f.linearEquiv.isMulCommutative.mp inferInstance
  let Γ := (linearClassEquiv f a w).symm γ
  let E := linearTopForget f a w h
  have hν := congrArg (fun Z : linearClassFamilies f a w ↦ Z.val ν)
    (E.apply_symm_apply Γ)
  exact top_coordinate_line h ((E.symm Γ).val ν) _
    (top_coordinate_read h _ f.linearEquiv _
      (hν.trans (linearClassEquiv_symm f a w γ ν)))

end Linear

section Unitary

variable [FiniteDimensional ℂ W] {X : UnitaryData W} (f : x.UnitaryFrame X B)
  (a : S n) (w : Fin n → ℤ) {A : Set (Action (lineGroup B X.group.subtype))}
  (h : letI := matrixTopology B; ClassConditions A)

abbrev unitaryTopFamilies : Type 1 :=
  letI := matrixTopology B
  letI := f.unitaryEquiv.isMulCommutative.mp inferInstance
  {P // TopFamily B (fun v : x.motions true ↦ f.unitaryEquiv (ray v))
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) 1 1 h P}

def unitaryTopForget :
    unitaryTopFamilies f a w h ≃ unitaryClassFamilies f a w :=
  letI := matrixTopology B
  letI := f.unitaryEquiv.isMulCommutative.mp inferInstance
  topFamilyEquiv B (fun v : x.motions true ↦ f.unitaryEquiv (ray v))
    (tensorFactor B X.group.subtype a)
    (matrixShift X.group.subtype 1
      (((x.circleGroup true).map f.unitaryEquiv.toMonoidHom).map
        (lineGroup B X.group.subtype).subtype) B a w) 1 1 h (unitary_automatic f a w)

def unitaryTopEquiv : unitaryTopFamilies f a w h ≃
    x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a) :=
  (unitaryTopForget f a w h).trans (unitaryClassEquiv f a w)

theorem unitaryTopEquiv_action (P : unitaryTopFamilies f a w h) (ν : Fin n → ℤ)
    (Y : SimpleObject A) (hY : topClass Y = P.val ν) (y : x.torus true) (v : Y.val.V) :
    Y.val.act (f.unitaryEquiv y) v = (unitaryTopEquiv f a w h P).atWeight (arrange a ν) y • v := by
  letI := matrixTopology B
  letI := f.unitaryEquiv.isMulCommutative.mp inferInstance
  change Y.val.act _ v =
    (unitaryClassEquiv f a w (unitaryTopForget f a w h P)).atWeight (arrange a ν) y • v
  rw [unitaryClassEquiv_apply]
  exact top_coordinate_action h (P.val ν) f.unitaryEquiv Y hY y v

theorem unitaryTopEquiv_symm (γ : x.Ordinary true (x.baseWeight true f.signed.matchingSigns w a)) (ν : Fin n → ℤ) :
    letI := matrixTopology B
    let χ := ((γ.atWeight (arrange a ν)).comp f.unitaryEquiv.symm.toMonoidHom)
    ∃ hc : Continuous χ, ((unitaryTopEquiv f a w h).symm γ).val ν =
      topClass (A := A) ⟨lineAction χ, h.lines χ hc, lineAction_simple χ⟩ := by
  letI := matrixTopology B
  letI := f.unitaryEquiv.isMulCommutative.mp inferInstance
  let Γ := (unitaryClassEquiv f a w).symm γ
  let E := unitaryTopForget f a w h
  have hν := congrArg (fun Z : unitaryClassFamilies f a w ↦ Z.val ν)
    (E.apply_symm_apply Γ)
  exact top_coordinate_line h ((E.symm Γ).val ν) _
    (top_coordinate_read h _ f.unitaryEquiv _
      (hν.trans (unitaryClassEquiv_symm f a w γ ν)))

end Unitary

end BMSZ.Counting.Symmetric.Marked.Cartan
