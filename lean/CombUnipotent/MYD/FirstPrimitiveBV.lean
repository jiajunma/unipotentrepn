import CombUnipotent.MYD.FirstPrimitive
import CombUnipotent.MYD.StarMarkNormalize

/-! # Restriction to the BV columns in (11.24)–(11.28)

Only the first pair is assumed primitive. No condition is imposed on
the later pairs beyond the ordinary good-parity orbit conditions.
-/

noncomputable section
namespace BMSZ.Orbit.MYD.FirstPrimitive
open SYD _root_.ILS _root_.ACResult Theta DualPart
open scoped Classical

variable {γ : RootType} {dp : DualPart} {x : ℕ} {q : Signs} {v : MarkedCycle}

/-- The signatures occurring with nonzero coefficient, just before (11.25). -/
def signAt (z : MarkedPoint) : ℤ × ℤ := ILS.sign (Classical.choose z.property)

theorem signAt_marked (E : ILS) : signAt E.marked = E.sign :=
  ILS.of_pad sign_pad (Subtype.ext (Classical.choose_spec E.marked.property))

def signaturesOf (v : MarkedCycle) : Finset (ℤ × ℤ) := v.support.image signAt

theorem descent_lift (J : ℤ × ℤ → ℤ) (xs : DualPart) (v : MarkedCycle) :
    descentSigns (lift J xs v) = signaturesOf v := by
  rw [descentSigns,lift_support,Finset.image_image,signaturesOf]
  apply Finset.image_congr
  rintro ⟨_,E,rfl⟩ _
  change descentSignAt (pushPoint J xs E.marked) = signAt E.marked
  rw [pushPoint_marked,push_descent,signAt_marked]

/-- All signatures, in the same marked diagram model used by (11.22). -/
theorem diagram_union (dp : DualPart) (γ : RootType) :
    DiagramSet dp γ = ⋃ q, markedFibre (ordinary γ) (bvCols dp γ) q := by
  simp_rw [markedFibre_bv]
  ext w
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨E,hE,rfl⟩
    exact ⟨sig E.unmark,E,hE,unmark_sig E,rfl⟩
  · rintro ⟨_,E,hE,_,rfl⟩
    exact ⟨E,hE,rfl⟩

theorem diagram_span (dp : DualPart) (γ : RootType) :
    Submodule.span ℤ (DiagramSet dp γ) = ⨆ q, fibreSpan (ordinary γ) (bvCols dp γ) q := by
  rw [diagram_union,Submodule.span_iUnion]
  rfl

def signedDiagrams (dp : DualPart) (γ : RootType) : Set SYD.Cycle :=
  ⋃ q, Quaternionic.Fibre (ordinary γ) (bvCols dp γ) q

/-- The actual bottom arrow, sharing one target real form across all sources. -/
def theta (dp : DualPart) (γ : RootType) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  liftMap (ordinary γ) (target (bvCols dp γ))

/-- The first pair of a C or M orbit is primitive. -/
structure Primitive (x : ℕ) (dp : DualPart) (γ : RootType) : Prop where
  orbit : OrbitInput (x :: dp) γ
  type : γ = .C ∨ γ = .M
  pair : 0 ∈ primitivePairs (x :: dp) γ

theorem fibre_le :
    fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) q ≤
      Submodule.span ℤ (DiagramSet dp γ.dualDescent) := by
  rw [diagram_span]
  exact le_iSup _ q

namespace Primitive
variable (h : Primitive x dp γ)
include h

theorem strict : first dp < x := ((primitive_zero_cm h.orbit h.type).mp h.pair).1

theorem columns : bvCols dp γ.dualDescent = (bvCols (x :: dp) γ).tail := by
  have hh := bvCols_descent h.orbit
  rw [show orbitDescent (x :: dp) γ = dp by cases γ <;> rfl,
    cm_extra h.orbit h.type,ite_eq_right h.strict.ne',addFirst_zero] at hh
  exact hh

theorem partition : Partition false (bvCols (x :: dp) γ) := by
  have hp := partition_bv h.orbit
  rcases h.type with rfl|rfl <;> exact hp

theorem source_eq : DiagramSet dp γ.dualDescent = source (ordinary γ) (bvCols (x :: dp) γ) := by
  rw [diagram_union,h.columns,ordinary_dual]
  rfl

theorem target_eq : DiagramSet (x :: dp) γ =
    markedFibre (ordinary γ) (bvCols (x :: dp) γ) (target (bvCols (x :: dp) γ)) := by
  rw [diagram_union]
  apply Set.Subset.antisymm _ (Set.subset_iUnion _ _)
  intro v hv
  obtain ⟨q,E,ht,hs,hq,rfl⟩ := Set.mem_iUnion.mp hv
  refine ⟨E,ht,hs,?_,rfl⟩
  have hd : oddFree (ordinary γ) = false := by rcases h.type with rfl|rfl <;> rfl
  have hb := ht.signed.balanced hd
  have hz := (sig_total _).trans (hs.size h.partition.sorted)
  rw [target,eqPair,Prod.ext_iff]
  omega

theorem theta_eq_generator (hv : v ∈ DiagramSet dp γ.dualDescent) :
    theta (x :: dp) γ v = lift γ.cmExponent (bvCols (x :: dp) γ) v := by
  rw [diagram_union] at hv
  obtain ⟨_,E,ht,hs,_,rfl⟩ := Set.mem_iUnion.mp hv
  have ha := situation_bv h.orbit (.inl rfl) ((typed_iff_validFor _ _).mp ht) hs
  have hd : defect (bvCols (x :: dp) γ) E = 0 := by
    rw [defect,hs.size (bvCols_spec h.orbit.tail).sorted,h.columns,Nat.sub_self]
  rw [ordinary_dual] at ht
  rw [theta,liftMap_ordinary,target,eqPair,cm_good h.type ha ht,hd,cm_zero _ h.type h.partition]

theorem theta_eq (hv : v ∈ Submodule.span ℤ (DiagramSet dp γ.dualDescent)) :
    theta (x :: dp) γ v = lift γ.cmExponent (bvCols (x :: dp) γ) v := by
  induction hv using Submodule.span_induction with
  | mem _ he => exact h.theta_eq_generator he
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul _ _ _ ha => rw [map_zsmul,map_zsmul,ha]

/-- (11.24) as the map on each source summand, with no conditions on coefficients. -/
theorem theta_fibre (hv : v ∈ fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) q) :
    theta (x :: dp) γ v = cm γ (γ.cmExponent (intPair q)) 0 (diagonal (bvCols (x :: dp) γ)) v := by
  rw [h.theta_eq (fibre_le hv)]
  rw [ordinary_dual,h.columns] at hv
  exact lift_fibre _ h.type h.partition hv

/-- (11.26), including the zero input and arbitrary cancellations. -/
theorem theta_signs (hv : v ∈ fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) q) :
    descentSigns (theta (x :: dp) γ v) = signaturesOf v ∧
      signaturesOf v = if v = 0 then ∅ else {intPair q} := by
  rw [h.theta_eq (fibre_le hv)]
  rw [ordinary_dual,h.columns] at hv
  exact ⟨descent_lift _ _ _, (descent_lift γ.cmExponent _ _).symm.trans
    (signs γ.cmExponent _ (γ := γ) hv)⟩

/-- Equation (11.27) on all marked diagrams of the two BV shapes. -/
theorem marked_bijection :
    Set.BijOn (theta (x :: dp) γ) (DiagramSet dp γ.dualDescent) (DiagramSet (x :: dp) γ) := by
  have hb := marked_bijOn γ.cmExponent h.type h.partition
  rw [← h.source_eq,← h.target_eq] at hb
  exact hb.congr (fun _ hv ↦ (h.theta_eq_generator hv).symm)

/-- The map in (11.24) has full image on integral cycles. -/
theorem map_span :
    (Submodule.span ℤ (DiagramSet dp γ.dualDescent)).map (theta (x :: dp) γ) =
      Submodule.span ℤ (DiagramSet (x :: dp) γ) := by
  rw [Submodule.map_span,h.marked_bijection.image_eq]

theorem injective_span :
    Set.InjOn (theta (x :: dp) γ) (Submodule.span ℤ (DiagramSet dp γ.dualDescent) :
      Set MarkedCycle) := by
  intro u hu v hv he
  rw [h.theta_eq hu,h.theta_eq hv] at he
  exact lift_injective _ _ he

/-- Equation (11.28) commutes with forgetting on every integral cycle. -/
theorem forget_theta (hv : v ∈ Submodule.span ℤ (DiagramSet dp γ.dualDescent)) :
    forget (theta (x :: dp) γ v) = signedLift (bvCols (x :: dp) γ) (forget v) := by
  rw [h.theta_eq hv,forget_lift]

theorem signed_target_eq : signedDiagrams (x :: dp) γ =
    Quaternionic.Fibre (ordinary γ) (bvCols (x :: dp) γ) (target (bvCols (x :: dp) γ)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_iUnion _ _)
  intro u hu
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hu
  have hv : putMarks u ∈ DiagramSet (x :: dp) γ := by
    rw [diagram_union]
    exact Set.mem_iUnion.mpr ⟨q,putMarks_mem hq⟩
  rw [h.target_eq] at hv
  simpa only [forget_putMarks] using forget_mem hv

/-- Equation (11.28) on all signed diagrams of the two BV shapes. -/
theorem signed_bijection :
    Set.BijOn (signedLift (bvCols (x :: dp) γ))
      (signedDiagrams dp γ.dualDescent) (signedDiagrams (x :: dp) γ) := by
  rw [h.signed_target_eq,signedDiagrams,h.columns,ordinary_dual]
  exact signed_bijOn h.type h.partition

end Primitive
end BMSZ.Orbit.MYD.FirstPrimitive
