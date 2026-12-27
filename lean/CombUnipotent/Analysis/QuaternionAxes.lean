import CombUnipotent.Analysis.HeisenbergChart

/-! # Real coordinates for the two Witt polarizations of the plane pair -/

noncomputable section
namespace BMSZ.Analysis.QuaternionAxes
open Heisenberg MeasureTheory
open scoped InnerProductSpace

abbrev Block := EuclideanSpace ℝ (Fin 4)
abbrev V := Block × Block

def packLinear : V ≃ₗ[ℝ] Coord 8 where
  toEquiv := ((WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toEquiv.prodCongr
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).toEquiv).trans (Fin.appendEquiv 4 4)
  map_add' x y := by
    change Fin.append (x.1 + y.1).ofLp (x.2 + y.2).ofLp = Fin.append x.1.ofLp x.2.ofLp +
      Fin.append y.1.ofLp y.2.ofLp
    funext i
    cases i using Fin.addCases <;> simp only [Pi.add_apply,Fin.append_left,Fin.append_right,
      PiLp.add_apply]
  map_smul' c x := by
    change Fin.append (c • x.1).ofLp (c • x.2).ofLp = c • Fin.append x.1.ofLp x.2.ofLp
    funext i
    cases i using Fin.addCases <;> simp only [Pi.smul_apply,Fin.append_left,Fin.append_right,
      PiLp.smul_apply]

def pack := packLinear.toContinuousLinearEquiv

theorem pack_eq (x y : Block) : pack (x,y) = Fin.append x.ofLp y.ofLp := rfl

@[simp] theorem pack_left (x : V) (i : Fin 4) : pack x (Fin.castAdd 4 i) = x.1 i :=
  Fin.append_left x.1.ofLp x.2.ofLp i

@[simp] theorem pack_right (x : V) (i : Fin 4) : pack x (Fin.natAdd 4 i) = x.2 i :=
  Fin.append_right x.1.ofLp x.2.ofLp i

def mirror (x : Block) : Block := WithLp.toLp 2 fun i ↦ if i = 0 then x i else -x i

theorem mirror_inv (x : Block) : mirror (mirror x) = x := by
  ext i
  by_cases h : i = 0 <;> simp [mirror,h]

def barLinear : Block ≃ₗ[ℝ] Block where
  toFun := mirror
  invFun := mirror
  left_inv := mirror_inv
  right_inv := mirror_inv
  map_add' x y := by
    ext i
    by_cases h : i = 0 <;> simp [mirror,h,add_comm]
  map_smul' c x := by
    ext i
    by_cases h : i = 0 <;> simp [mirror,h]

def bar := barLinear.toContinuousLinearEquiv

@[simp] theorem bar_apply (x : Block) (i : Fin 4) :
    bar x i = if i = 0 then x i else -x i := rfl

@[simp] theorem bar_bar (x : Block) : bar (bar x) = x := mirror_inv x

@[simp] theorem bar_inner (x y : Block) : ⟪bar x,bar y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i = 0 <;> simp [h]

theorem pack_dot (x y : V) : dot (pack x) (pack y) =
    ⟪x.1,y.1⟫_ℝ + ⟪x.2,y.2⟫_ℝ := by
  rw [dot,Fin.sum_univ_add (a := 4) (b := 4),PiLp.inner_apply,PiLp.inner_apply]
  simp only [pack_left,pack_right]
  simp [mul_comm]

def axis (q p : V) (z : ℝ) : Point 8 := ⟨pack q,pack p,z⟩

theorem axis_surj (h : Point 8) : ∃ q p z, h = axis q p z :=
  ⟨pack.symm h.q,pack.symm h.p,h.z,by simp [axis]⟩

theorem axis_mul (q p r s : V) (a b : ℝ) :
    axis q p a * axis r s b = axis (q+r) (p+s)
      (a+b+((⟪s.1,q.1⟫_ℝ+⟪s.2,q.2⟫_ℝ)-(⟪p.1,r.1⟫_ℝ+⟪p.2,r.2⟫_ℝ))) := by
  simp only [axis,Point.mul_def,pack_dot,map_add]

def forward (x : Point 8) : Point 8 :=
  let q := pack.symm x.q
  let p := pack.symm x.p
  axis (bar q.1,bar p.2) (bar p.1,-bar q.2) x.z

def backward (x : Point 8) : Point 8 :=
  let q := pack.symm x.q
  let p := pack.symm x.p
  axis (bar q.1,-bar p.2) (bar p.1,bar q.2) x.z

theorem forward_axis (q p : V) (z : ℝ) :
    forward (axis q p z) = axis (bar q.1,bar p.2) (bar p.1,-bar q.2) z := by
  simp [forward,axis]

theorem backward_axis (q p : V) (z : ℝ) :
    backward (axis q p z) = axis (bar q.1,-bar p.2) (bar p.1,bar q.2) z := by
  simp [backward,axis]

def change : Point 8 ≃* Point 8 where
  toFun := forward
  invFun := backward
  left_inv x := by
    obtain ⟨q,p,z,rfl⟩ := axis_surj x
    simp [forward_axis,backward_axis]
  right_inv x := by
    obtain ⟨q,p,z,rfl⟩ := axis_surj x
    simp [forward_axis,backward_axis]
  map_mul' x y := by
    obtain ⟨q,p,a,rfl⟩ := axis_surj x
    obtain ⟨r,s,b,rfl⟩ := axis_surj y
    rw [axis_mul,forward_axis,forward_axis,forward_axis,axis_mul]
    simp only [Prod.fst_add,Prod.snd_add,map_add,neg_add,Prod.mk_add_mk,inner_neg_left,
      bar_inner,real_inner_comm p.2 r.2,real_inner_comm s.2 q.2]
    congr 1
    ring

theorem change_axis (q p : V) (z : ℝ) :
    change (axis q p z) = axis (bar q.1,bar p.2) (bar p.1,-bar q.2) z :=
  forward_axis q p z

end BMSZ.Analysis.QuaternionAxes
