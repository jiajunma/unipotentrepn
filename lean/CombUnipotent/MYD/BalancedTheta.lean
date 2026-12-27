import CombUnipotent.MYD.FirstPrimitiveBV
import CombUnipotent.MYD.BalancedIntegral

/-! # Equations (11.30)–(11.32) on the full BV fibre -/

noncomputable section
namespace BMSZ.Orbit.MYD
open SYD _root_.ILS _root_.ACResult Theta DualPart
open FirstPrimitive
open scoped Classical

variable {dp : DualPart} {γ : RootType} {x : ℕ} {q : Signs} {v : MarkedCycle}

/-- The bottom map of (11.24) on a balanced first pair, without any
assumption that the cycle comes from a painting. -/
theorem balanced_theta (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (hx : x = first dp)
    (hv : v ∈ fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) q) :
    theta (x :: dp) γ v = cm γ (γ.cmExponent (intPair q)) 1 0 v := by
  have hc := cm_extra h hm
  rw [ite_eq_left hx] at hc
  have he : first (bvCols (x :: dp) γ) = second (bvCols (x :: dp) γ) :=
    bvExtra_balanced h (by omega)
  have hd : diagonal (bvCols (x :: dp) γ) = 0 := by simp [diagonal,he]
  have hk := bvCols_dimension_step h
  rw [show orbitDescent (x :: dp) γ = dp by cases γ <;> rfl, hc] at hk
  unfold fibreSpan at hv
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨E,ht,hs,hq,rfl⟩ := hv
    have ha := situation_bv h (.inl rfl) ((typed_iff_validFor _ _).mp ht) hs
    have hb : defect (bvCols (x :: dp) γ) E = 1 := by
      rw [defect,hs.size (bvCols_spec h.tail).sorted,(bvCols_spec h.tail).dimension,hk,
        Nat.add_sub_cancel_left]
    rw [ordinary_dual] at ht
    rw [theta,liftMap_ordinary,target,eqPair,cm_good hm ha ht,hd,hb,unmark_sig,hq]
    rfl
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul _ _ _ ha => rw [map_zsmul,map_zsmul,ha]

/-- The two branches have disjoint descent signatures, cannot cancel
one another and preserve multiplicity freeness on their sum. -/
theorem balanced_11_30_32 (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (hx : x = first dp)
    (hv : v ∈ fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) q) :
    let j := γ.cmExponent (intPair q)
    let A := cmCut (1,0) j v
    let B := cmCut (0,1) j v
    let L := theta (x :: dp) γ v
    L = A + B ∧
    descentSigns A ⊆ {((q.1 : ℤ)-1,(q.2 : ℤ))} ∧
    descentSigns B ⊆ {((q.1 : ℤ),(q.2 : ℤ)-1)} ∧
    Disjoint (descentSigns A) (descentSigns B) ∧
    (L ≠ 0 ↔ A ≠ 0 ∨ B ≠ 0) ∧
    (MultiplicityFree v → MultiplicityFree L) := by
  rw [balanced_theta h hm hx hv]
  intro j A B L
  refine ⟨balanced_formula γ j v,?_,?_,cmCut_disjoint hv (by decide) j,
    balanced_ne_zero hv γ j,fun hf ↦ hf.cm hv _ _ _ _⟩
  · simpa [A,intPair,absPair,Prod.mk_sub_mk] using cmCut_signed hv (1,0) j
  · simpa [B,intPair,absPair,Prod.mk_sub_mk] using cmCut_signed hv (0,1) j

end BMSZ.Orbit.MYD
