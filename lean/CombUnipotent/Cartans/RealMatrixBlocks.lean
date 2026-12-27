import CombUnipotent.Cartans.RealMatrixOrbits

/-! # Restoring the two and four lines in each orthogonal Cartan block -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change.Parts
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData

variable {I : Type} [LinearOrder I] {D : FormData I} (P : Parts D)
abbrev Index := LinesOf P.t P.s P.r (Fin P.a)
abbrev Key := Classes P.t P.s P.r P.a
def baseLine (k : P.Key) := (P.base k).val

def key : P.Index → P.Key
  | (inl (j,_),_) => inl j
  | (inr k,_) => inr k

def step (i : I) (u v : Bool) : I :=
  if u then if v then D.real i else D.grade i else if v then D.partner i else i

def side : P.Index → Bool
  | (inl (_,a),_) => a
  | (inr _,_) => false

def index (x : P.Index) := step (D := D) (P.baseLine (P.key x)) (P.side x) x.2

theorem least_base (k : P.Key) : least D (P.baseLine k) = P.baseLine k :=
  (P.base k).property.1
theorem not_single (k : P.Key) : D.partner (P.baseLine k) ≠ P.baseLine k :=
  (P.base k).property.2

theorem plane_real (k : Fin P.s ⊕ Fin P.r) :
    D.real (P.baseLine (inr (inl k))) = D.partner (P.baseLine (inr (inl k))) := by
  apply D.partner.injective
  rw [D.partner_sq]
  exact P.compact k

theorem index_partner (x : P.Index) :
    P.index (Paired.swap _ x) = D.partner (P.index x) := by
  rcases x with ⟨⟨u,_|_⟩|k,_|_⟩ <;>
    simp [index,side,key,step,grade_apply,D.partner_sq]

theorem index_real (x : P.Index) :
    P.index (bar P.t P.s P.r (Fin P.a) x) = D.real (P.index x) := by
  rcases x with ⟨⟨u,_|_⟩|(k|a),_|_⟩ <;>
    norm_num [index,side,key,step,bar,onLines_apply,realAction,complexPair,Lines.compact,
      D.commute,D.real_sq,D.partner_sq,grade_apply,plane_real,
      show ∀ a, D.real (P.baseLine (inr (inr a))) = P.baseLine (inr (inr a)) from P.split]

theorem least_index (x : P.Index) : least D (P.index x) = P.baseLine (P.key x) := by
  rw [index,step]
  split_ifs <;> simp only [least_real,least_grade,least_partner,least_base]

theorem not_fixed (x : P.Index) : D.partner (P.index x) ≠ P.index x := by
  rw [index,step]
  have h := P.not_single (P.key x)
  split_ifs
  · rw [← D.commute]
    exact D.real.injective.ne h
  · rw [grade_apply,D.partner_sq,← D.commute]
    exact D.real.injective.ne h.symm
  · rw [D.partner_sq]
    exact h.symm
  · exact h

theorem four_different (j : Fin P.t) :
    let i := P.baseLine (inl j)
    D.partner i ≠ i ∧ D.real i ≠ i ∧ D.grade i ≠ i ∧
    D.real i ≠ D.partner i ∧ D.grade i ≠ D.partner i ∧ D.grade i ≠ D.real i := by
  let i := P.baseLine (inl j)
  have hp : D.partner i ≠ i := P.not_single _
  have hr : D.real i ≠ i := (P.four j).2
  have hg : D.grade i ≠ i := (P.four j).1
  refine ⟨hp,hr,hg,fun h ↦ hg ?_,D.partner.injective.ne hr,?_⟩
  · rw [grade_apply,h,D.partner_sq]
  · rw [grade_apply,← D.commute]
    exact D.real.injective.ne hp

theorem injective : Function.Injective P.index := by
  intro x y he
  have hk : P.key x = P.key y := by
    apply P.base.injective
    apply Subtype.ext
    rw [← show least D (P.index x) = (P.base (P.key x)).val from P.least_index x,he]
    exact P.least_index _
  rcases x with ⟨⟨j,u⟩|k,v⟩ <;> rcases y with ⟨⟨l,w⟩|m,z⟩ <;>
    simp only [key,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at hk
  · subst l
    have h := P.four_different j
    cases u <;> cases v <;> cases w <;> cases z <;>
      simp only [index,side,key,step,Bool.false_eq_true,ite_false,ite_true] at he <;> grind
  · subst m
    have h := P.not_single (inr k)
    cases v <;> cases z <;> simp [index,key,side,step] at he <;> grind

end BMSZ.Counting.RealMatrix.Change.Parts
