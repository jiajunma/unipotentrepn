import CombUnipotent.Analysis.QuaternionFour
import CombUnipotent.Analysis.QuaternionPairException
import CombUnipotent.Analysis.HeisenbergLinearLift

/-! # Two Witt planes in the same real polarization -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
abbrev Blocks := QFour.Space
open QMat (Column Sp Ostar)

def joinLinear : (Coord 8 × Coord 8) ≃ₗ[ℝ] Coord 16 where
    toEquiv := Fin.appendEquiv 8 8
    map_add' x y := by
      change Fin.append (x.1+y.1) (x.2+y.2) =
        Fin.append x.1 x.2 + Fin.append y.1 y.2
      funext i
      cases i using Fin.addCases <;> simp only [Pi.add_apply,Fin.append_left,Fin.append_right]
    map_smul' c x := by
      change Fin.append (c • x.1) (c • x.2) = c • Fin.append x.1 x.2
      funext i
      cases i using Fin.addCases <;> simp only [Pi.smul_apply,Fin.append_left,Fin.append_right]

def join := joinLinear.toContinuousLinearEquiv

theorem join_vol : MeasurePreserving join := by
  let e : Coord 8 × Coord 8 ≃ᵐ Coord 16 :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)
  have he : MeasurePreserving e :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ ℝ))
  have h : ⇑join = e := by
    funext z i
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := 8) (n := 8)).surjective i
    simp only [e,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    cases i with
    | inl i => exact Fin.append_left z.1 z.2 i
    | inr i => exact Fin.append_right z.1 z.2 i
  rwa [h]

def pack : Blocks ≃L[ℝ] Coord 16 :=
  (QuaternionAxes.pack.prodCongr QuaternionAxes.pack).trans join

@[simp] theorem first (x : Blocks) (i : Fin 8) :
    pack x (Fin.castAdd 8 i) = QuaternionAxes.pack x.1 i :=
  Fin.append_left (QuaternionAxes.pack x.1) (QuaternionAxes.pack x.2) i

@[simp] theorem last (x : Blocks) (i : Fin 8) :
    pack x (Fin.natAdd 8 i) = QuaternionAxes.pack x.2 i :=
  Fin.append_right (QuaternionAxes.pack x.1) (QuaternionAxes.pack x.2) i

theorem pack_vol : MeasurePreserving pack :=
  join_vol.comp (QuaternionAxes.pack_volume.prod QuaternionAxes.pack_volume)

theorem pack_dot (x y : Blocks) : dot (pack x) (pack y) = QFour.dot x y := by
  rw [dot,Fin.sum_univ_add (a := 8) (b := 8)]
  simp only [first,last]
  exact congrArg₂ (· + ·) (QuaternionAxes.pack_dot _ _) (QuaternionAxes.pack_dot _ _)

def point (q p : Blocks) (z : ℝ) : Point 16 := ⟨pack q,pack p,z⟩

theorem surj (x : Point 16) : ∃ q p z, x = point q p z :=
  ⟨pack.symm x.q,pack.symm x.p,x.z,by simp [point]⟩

theorem point_ext {q p q' p' : Blocks} {z z' : ℝ} :
    point q p z = point q' p' z' ↔ q = q' ∧ p = p' ∧ z = z' := by
  simp [point]


end BMSZ.Analysis.Principal.Model.Doubled
