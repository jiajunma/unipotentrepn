import CombUnipotent.Cartans.SpWeyl

/-! # Symplectic and metaplectic signed frames and their commuting actions -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Sum

variable {T A B G : Type} {k : ℕ} {m : Bool}

/-- The full cross-action group. The integral subgroup is imposed when
evaluating the source trace. -/
abbrev Cross (B G : Type) := SignedPerm B × SignedPerm G

/-- For m false the good block is integral and for m true it is half-integral. -/
@[ext] structure ParameterFrame (m : Bool) (e : B ⊕ G ≃ Space T A k) where
  chart : SignedPerm (Space T A k)
  data : Assignment T A
  compatible : ∀ i, goodAt m data (chart.π (e i)) = i.isRight

variable {e : B ⊕ G ≃ Space T A k}

namespace ParameterFrame

def changeBy (w : Normal T A k) (v : ParameterFrame m e) : ParameterFrame m e where
  chart := includeNormal w * v.chart
  data := w • v.data
  compatible i := (goodAt_image m w v.data _).trans (v.compatible i)

instance : MulAction (Normal T A k) (ParameterFrame m e) where
  smul := changeBy
  one_smul v := ParameterFrame.ext
    (by change includeNormal 1 * v.chart = _; rw [map_one,one_mul]) (one_smul _ v.data)
  mul_smul w z v := ParameterFrame.ext
    (by change includeNormal (w*z) * v.chart = _; rw [map_mul,mul_assoc]; rfl)
    (mul_smul _ _ v.data)

def rightBy (u : Cross B G) (v : ParameterFrame m e) : ParameterFrame m e where
  chart := v.chart * (block e u)⁻¹
  data := v.data
  compatible i := by
    obtain ⟨j,hj⟩ := e.surjective ((block e u).π.symm (e i))
    change goodAt m v.data (v.chart.π ((block e u).π.symm (e i))) = _
    rw [← hj,v.compatible]
    have h := (fixes_symm _ _).mpr (block_fixes e u) (e i)
    rwa [← hj,coloring_apply,coloring_apply] at h

instance : MulAction (Cross B G) (ParameterFrame m e) where
  smul := rightBy
  one_smul v := ParameterFrame.ext
    (by change v.chart * (block e 1)⁻¹ = _; rw [map_one,inv_one,mul_one]) rfl
  mul_smul u w v := ParameterFrame.ext
    (by change v.chart * (block e (u*w))⁻¹ = _; rw [map_mul,mul_inv_rev,← mul_assoc]; rfl) rfl

theorem commuting (u : Cross B G) (w : Normal T A k) (v : ParameterFrame m e) :
    u • (w • v) = w • (u • v) := ParameterFrame.ext (mul_assoc _ _ _) rfl

theorem fiber (v z : ParameterFrame m e) :
    (∃ u : Cross B G, u • v = z) ↔ v.data = z.data := by
  constructor
  · rintro ⟨u,rfl⟩
    rfl
  · intro he
    have hf : Wreath.Fixes (coloring e) (z.chart⁻¹ * v.chart).π := by
      intro i
      obtain ⟨j,rfl⟩ := e.surjective i
      obtain ⟨k,hk⟩ := e.surjective (z.chart.π.symm (v.chart.π (e j)))
      change coloring e (z.chart.π.symm (v.chart.π (e j))) = _
      rw [← hk,coloring_apply,coloring_apply,← z.compatible,← v.compatible,hk,he]
      simp
    obtain ⟨u,hu⟩ := (block_range _ _).mpr hf
    refine ⟨u,ParameterFrame.ext ?_ he⟩
    change v.chart * (block e u)⁻¹ = z.chart
    rw [hu,mul_inv_rev,inv_inv,mul_inv_cancel_left]

end ParameterFrame

abbrev Point (m : Bool) (e : B ⊕ G ≃ Space T A k) :=
  MulAction.orbitRel.Quotient (Normal T A k) (ParameterFrame m e)

namespace ParameterFrame

def point (v : ParameterFrame m e) : Point m e := Quotient.mk _ v

theorem point_eq (v z : ParameterFrame m e) : v.point = z.point ↔ ∃ w : Normal T A k, w • z = v :=
  Quotient.eq

private def move (u : Cross B G) : Point m e → Point m e :=
  Quotient.map (u • ·) (by
    rintro v z ⟨w,rfl⟩
    exact ⟨w,(commuting u w z).symm⟩)

instance : MulAction (Cross B G) (Point m e) where
  smul := move
  one_smul := by rintro ⟨v⟩; exact congrArg point (one_smul (Cross B G) v)
  mul_smul := by rintro x y ⟨v⟩; exact congrArg point (mul_smul x y v)

theorem point_smul (u : Cross B G) (v : ParameterFrame m e) :
    (u • v).point = u • v.point := rfl

theorem same (v z : ParameterFrame m e) :
    (∃ u : Cross B G, u • v.point = z.point) ↔ ∃ w : Normal T A k, w • v.data = z.data := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨w,hw⟩ := (point_eq z (u • v)).mp hu.symm
    exact ⟨w,congrArg ParameterFrame.data hw⟩
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu⟩ := (fiber (w • v) z).mpr hw
    exact ⟨u,((point_eq z (u • v)).mpr ⟨w,(commuting u w v).symm.trans hu⟩).symm⟩

def Returns (v : ParameterFrame m e) (w : Cross B G) (g : Normal T A k) : Prop :=
  g • v.data = v.data ∧ includeNormal g * v.chart = v.chart * block e w

abbrev Stab (v : ParameterFrame m e) := MulAction.stabilizer (Cross B G) v.point

theorem returns_iff (v : ParameterFrame m e) (u : Cross B G) :
    u ∈ v.Stab ↔ ∃ g, v.Returns u g := by
  rw [MulAction.mem_stabilizer_iff,eq_comm,← point_smul,point_eq]
  apply exists_congr
  intro w
  rw [ParameterFrame.ext_iff,and_comm,Returns]
  refine and_congr Iff.rfl ?_
  change includeNormal w * (v.chart * (block e u)⁻¹) = v.chart ↔ _
  rw [← mul_assoc,mul_inv_eq_iff_eq_mul]

end ParameterFrame

end BMSZ.Counting.CartanSp
