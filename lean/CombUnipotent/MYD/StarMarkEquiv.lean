import CombUnipotent.MYD.MarkedSpan

/-! # Positive markings and the inverse of (9.27) in the quaternionic types -/

namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS
variable {s : Kind} {E : ILS} {F : SYD}

/-- Quaternionic row conditions rule out negative marks at every length. -/
theorem Typed.star_positive (h : Typed s E) (hq : quaternionic s) :
    positive E.unmark = E := by
  induction E generalizing s with
  | nil => rfl
  | cons z E ih =>
    rw [Typed] at h
    have hn := h.1.2.resolve_left (fun hf ↦ Bool.false_ne_true (hf.2.symm.trans hq))
    have hz : intPair (absPair z) = z := by simp only [intPair,absPair,Prod.ext_iff]; omega
    rw [unmark_cons]
    change intPair _ :: positive (ILS.unmark E) = _
    rw [hz,ih h.2 (by rwa [quaternionic_dual])]

theorem positive_rows (F : SYD) (i : ℕ) :
    (positive F).markedRows i = intPair (value F i) := by
  induction F generalizing i with
  | nil => simp [positive,markedRows,value,intPair]
  | cons a F ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- A map on actual row functions, independent of terminal zero pairs. -/
def positivePoint (x : SYD.Point) : MarkedPoint :=
  ⟨fun i ↦ intPair (x.val i),by
    obtain ⟨_,F,rfl⟩ := x
    exact ⟨positive F,funext (positive_rows F)⟩⟩

theorem positivePoint_eq (F : SYD) : positivePoint (point F) = (positive F).marked :=
  Subtype.ext (funext (positive_rows F)).symm

theorem forget_positivePoint (x : SYD.Point) : forgetPoint (positivePoint x) = x := by
  obtain ⟨_,F,rfl⟩ := x
  change forgetPoint (positivePoint (point F)) = point F
  rw [positivePoint_eq,forgetPoint_eq,positive_unmark]

def markedPoints (s : Kind) : Set MarkedPoint := ILS.marked '' {E : ILS | Typed s E}
def signedPoints (s : Kind) : Set SYD.Point := point '' {F : SYD | SYD.Typed s F}

theorem positive_forgetPoint (hq : quaternionic s) {x : MarkedPoint} (hx : x ∈ markedPoints s) :
    positivePoint (forgetPoint x) = x := by
  obtain ⟨E,hE,rfl⟩ := hx
  rw [forgetPoint_eq,positivePoint_eq,Typed.star_positive hE hq]

/-- The pointwise bijection of all admissible row functions, without a
shape, width, or signature bound. -/
def starPoints (hq : quaternionic s) : markedPoints s ≃ signedPoints s where
  toFun x := ⟨forgetPoint x.val,by
    obtain ⟨E,hE,he⟩ := x.prop
    exact ⟨E.unmark, Typed.signed hE, by rw [← he,forgetPoint_eq]⟩⟩
  invFun y := ⟨positivePoint y.val,by
    obtain ⟨F,hF,hf⟩ := y.prop
    exact ⟨positive F,positive_typed hF,by rw [← hf,positivePoint_eq]⟩⟩
  left_inv x := Subtype.ext (positive_forgetPoint hq x.prop)
  right_inv y := Subtype.ext (forget_positivePoint y.val)

/-- Linear extension of the positive marking, also defined on untyped cycles. -/
noncomputable def putMarks : SYD.Cycle →ₗ[ℤ] MarkedCycle :=
  Finsupp.lmapDomain ℤ ℤ positivePoint

theorem putMarks_basis (F : SYD) : putMarks (basis F) = generator (positive F) := by
  rw [putMarks,basis,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,positivePoint_eq]
  rfl

theorem forget_putMarks (v : SYD.Cycle) : forget (putMarks v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add _ _ hx hy => rw [map_add,map_add,hx,hy]
  | single x n =>
    rw [putMarks,forget,Finsupp.lmapDomain_apply,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single,Finsupp.mapDomain_single,forget_positivePoint]

theorem putMarks_forget (hq : quaternionic s) {v : MarkedCycle} (hv : v ∈ markedSpan s) :
    putMarks (forget v) = v := by
  refine ext_on_typed (f := putMarks.comp forget) (g := LinearMap.id) ?_ hv
  intro E hE
  rw [LinearMap.comp_apply,forget_generator,putMarks_basis,hE.star_positive hq,LinearMap.id_apply]

theorem putMarks_typed {v : SYD.Cycle} (hv : v ∈ signedSpan s) :
    putMarks v ∈ markedSpan s := by
  unfold signedSpan at hv
  induction hv using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨F,hF,rfl⟩ := hm
    rw [putMarks_basis]
    exact generator_mem (positive_typed hF)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a _ _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ a hx

/-- Forgetting is a linear isomorphism on the two quaternionic spans. -/
noncomputable def starSpan (hq : quaternionic s) : markedSpan s ≃ₗ[ℤ] signedSpan s where
  toFun v := ⟨forget v.val,by rw [← forget_surjective]; exact ⟨v.val,v.prop,rfl⟩⟩
  invFun w := ⟨putMarks w.val,putMarks_typed w.prop⟩
  left_inv v := Subtype.ext (putMarks_forget hq v.prop)
  right_inv w := Subtype.ext (forget_putMarks w.val)
  map_add' x y := Subtype.ext (map_add forget x.val y.val)
  map_smul' a x := Subtype.ext (map_smul forget a x.val)

theorem starSpan_apply (hq : quaternionic s) (v : markedSpan s) :
    (starSpan hq v).val = forget v.val := rfl

theorem starSpan_symm (hq : quaternionic s) (v : signedSpan s) :
    ((starSpan hq).symm v).val = putMarks v.val := rfl

end BMSZ.Orbit.MYD
