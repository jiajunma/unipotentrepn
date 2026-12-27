import CombUnipotent.CountingProof.ATower
import CombUnipotent.CountingProof.APaper

/-! # A one-step inverse to the unitary painting descent

Given the smaller painting and the original ordered signature, recover
the discarded signed multiplicities, or detect impossibility. The test is
exact on the box rule of Construction Lemma 12.3.
-/

namespace BMSZ.TypeA.Tower
open Orbit

variable {μ : YoungDiagram} {z a : Signs} {E F : SYD} {x : ℕ} {xs : DualPart}

/-- Contribution already forced by a known lower signed diagram.
All subtractions below are guarded by a coordinatewise comparison. -/
def base (F : SYD) : Signs :=
  (F.sig.1 + F.fc.2,F.sig.2 + F.fc.1)

theorem base_tail (F : SYD) : base F = addPair (SYD.sig F.tail) F.rows := by
  cases F with
  | nil => rfl
  | cons b F =>
    have := SYD.fc_total F
    simp only [base,addPair,SYD.sig,SYD.fc,SYD.rows,Prod.mk.injEq,List.tail_cons]
    omega

theorem sig_cons (a : Signs) (F : SYD) : SYD.sig (a::F) = a + base F := by
  simp [SYD.sig,base,Prod.ext_iff,Nat.add_assoc]

def lift? (z : Signs) (F : SYD) : Option SYD :=
  if base F ≤ z then some ((z - base F)::F) else none

theorem lift?_cons :
    lift? z F = some (a :: E) ↔ E = F ∧ SYD.sig (a :: E) = z := by
  rw [lift?,sig_cons]
  split
  · next h =>
    rw [Option.some.injEq,List.cons.injEq]
    obtain ⟨h₁,h₂⟩ := h
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,Prod.ext (Nat.sub_add_cancel h₁) (Nat.sub_add_cancel h₂)⟩
    · rintro ⟨rfl,he⟩
      rw [← he]
      simp [Prod.ext_iff]
  · next h =>
    simp only [reduceCtorEq,false_iff,not_and]
    rintro rfl he
    exact h (he ▸ show base E ≤ a + base E from ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩)

theorem lift?_spec :
    lift? z F = some E ↔ E ≠ [] ∧ E.tail = F ∧ E.sig = z := by
  cases E with
  | nil => simp [lift?]
  | cons a E => simpa using (lift?_cons (z := z) (F := F) (a := a) (E := E))

theorem lift?_none : lift? z F = none ↔ ¬ base F ≤ z := by simp [lift?]

/-- The size equation forces exactly the missing first column. -/
theorem lifted_cols (hl : lift? z F = some E) (hf : F.cols = xs)
    (hz : z.1 + z.2 = x + xs.sum) : E.cols = x :: xs := by
  obtain ⟨hn,ht,he⟩ := lift?_spec.mp hl
  have hs := SYD.sig_total E
  rw [he] at hs
  cases E with
  | nil => contradiction
  | cons a E =>
    change E = F at ht
    rw [ht,SYD.cols,hf,List.sum_cons] at hs
    rw [ht,SYD.cols,hf]
    exact congrArg (· :: xs) (by omega)

theorem ua_lift_iff (hμ : μ.colLens ≠ []) (u : UA μ) (v : UA μ.shiftLeft) :
    lift? z (unitaryEquiv μ.shiftLeft v).val = some (unitaryEquiv μ u).val ↔
      u.Rule v ∧ signature u.val = z := by
  have hn : (unitaryEquiv μ u).val ≠ [] := by
    intro h
    exact hμ (by rw [← (unitaryEquiv μ u).property,h]; rfl)
  rw [lift?_spec,and_iff_right hn,unitary_signature,← u.signed_descend,u.rule_iff]
  have he : (unitaryEquiv μ.shiftLeft u.descend).val = (unitaryEquiv μ.shiftLeft v).val ↔
      v = u.descend :=
    ⟨fun e ↦ (unitaryEquiv _).injective (Subtype.ext e.symm),by rintro rfl; rfl⟩
  rw [he]

/-- The exact inverse condition on the paper's two clauses in Lemma 12.3.
The empty diagram is terminal and is never treated as a lift. -/
theorem ua_lift_exists_iff (hμ : μ.colLens ≠ []) (v : UA μ.shiftLeft) (z : Signs) :
    (∃! u : UA μ, u.Rule v ∧ signature u.val = z) ↔
      z.1 + z.2 = μ.card ∧ base (unitaryEquiv μ.shiftLeft v).val ≤ z := by
  constructor
  · rintro ⟨u,hu,_⟩
    have hl := (ua_lift_iff hμ u v).mpr hu
    have ht := SYD.sig_total (unitaryEquiv μ u).val
    rw [(lift?_spec.mp hl).2.2,(unitaryEquiv μ u).property,YoungDiagram.sum_colLens_eq_card] at ht
    refine ⟨ht,by_contra fun h ↦ ?_⟩
    rw [lift?_none.mpr h] at hl
    contradiction
  · rintro ⟨hz,hb⟩
    let F := (unitaryEquiv μ.shiftLeft v).val
    let E : SYD := (z - base F)::F
    have hl : lift? z F = some E := ite_eq_left hb
    have hc : E.cols = μ.colLens := by
      have hf : F.cols = μ.colLens.tail := (unitaryEquiv _ v).property.trans (shift_cols _)
      rw [← YoungDiagram.sum_colLens_eq_card] at hz
      cases h : μ.colLens with
      | nil => contradiction
      | cons x xs =>
        rw [h] at hf hz
        exact lifted_cols hl hf hz
    let u := (unitaryEquiv μ).symm ⟨E,hc⟩
    have he : (unitaryEquiv μ u).val = E :=
      congrArg Subtype.val ((unitaryEquiv μ).apply_symm_apply ⟨E,hc⟩)
    refine ⟨u,(ua_lift_iff hμ u v).mp (by rw [he]; exact hl),?_⟩
    intro w hw
    apply (unitaryEquiv μ).injective
    apply Subtype.ext
    rw [he]
    exact Option.some.inj (((ua_lift_iff hμ w v).mpr hw).symm.trans hl)

namespace OnBoxes

open Paper

def rule (u : PAPU μ) (v : PAPU μ.shiftLeft) : Prop :=
  ∀ i j, (i,j) ∈ μ.shiftLeft →
    (((extend u.val).paint i (j+1) = .dot ∨ (extend u.val).paint i (j+1) = .s) →
      (extend v.val).paint i j = .dot ∨ (extend v.val).paint i j = .s) ∧
    ((extend u.val).paint i (j+1) = .r → (extend v.val).paint i j = .r)

def data (u : PAPU μ) : SYD := (unitaryEquiv μ (papUnitary μ u)).val

def descend (u : PAPU μ) : PAPU μ.shiftLeft :=
  (papUnitary _).symm (papUnitary μ u).descend

theorem rule_iff (u : PAPU μ) (v : PAPU μ.shiftLeft) : rule u v ↔ v = descend u := by
  change (papUnitary μ u).Rule (papUnitary _ v) ↔ _
  rw [UA.rule_iff,descend,Equiv.eq_symm_apply]

theorem descend_data (u : PAPU μ) : data (descend u) = (data u).tail := by
  rw [data,descend,Equiv.apply_symm_apply]
  exact UA.signed_descend _

theorem lift_iff (hμ : μ.colLens ≠ []) (u : PAPU μ) (v : PAPU μ.shiftLeft) (z : Signs) :
    lift? z (data v) = some (data u) ↔ rule u v ∧ signature (extend u.val) = z :=
  ua_lift_iff hμ (papUnitary μ u) (papUnitary _ v)

theorem lift_exists_iff (hμ : μ.colLens ≠ []) (v : PAPU μ.shiftLeft) (z : Signs) :
    (∃! u : PAPU μ, rule u v ∧ signature (extend u.val) = z) ↔
      z.1 + z.2 = μ.card ∧ base (data v) ≤ z := by
  rw [data,← ua_lift_exists_iff hμ (papUnitary _ v)]
  exact (papUnitary μ).existsUnique_congr (fun _ ↦ Iff.rfl)

end OnBoxes
end BMSZ.TypeA.Tower
