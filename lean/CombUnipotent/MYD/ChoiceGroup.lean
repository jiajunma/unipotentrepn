import CombUnipotent.MYD.ChoiceMarks
import CombUnipotent.MYD.MarkedSpan
import Mathlib.Data.Finset.SymmDiff

/-!
# The commuting choice and determinant actions on marked rows and cycles

Selections need not be primitive. Every finite mask and exterior bit acts on rows.
The action preserves all unsigned row lengths, so it also acts after zero padding
is forgotten. Its integral linear extension permits arbitrary signed coefficients.
-/

namespace DualPart.Choice
open BMSZ.Orbit
open ILS (MarkedPoint MarkedCycle)
open scoped symmDiff

def transform (γ : RootType) (w : PPSet) (e : Fin 2) (E : ILS) : ILS :=
  (change γ w E).innerPreTwist e

private theorem card_symmDiff (u v : PPSet) :
    (u ∆ v).card + 2 * (u ∩ v).card = u.card + v.card := by
  have hs : u ∩ v ⊆ u ∪ v :=
    fun _ hx ↦ Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hx).1)
  have ht := Finset.card_sdiff_add_card_eq_card hs
  have hu := Finset.card_union_add_card_inter u v
  rw [symmDiff_eq_sup_sdiff_inf]
  change ((u ∪ v) \ (u ∩ v)).card + _ = _
  omega

theorem through_symmDiff (γ : RootType) (w v : PPSet) (i : ℕ) :
    through γ (w ∆ v) i + 2 * through γ (w ∩ v) i = through γ w i + through γ v i := by
  have hd : (w ∆ v).filter (reaches γ i) =
      w.filter (reaches γ i) ∆ v.filter (reaches γ i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_symmDiff]
    tauto
  have hi : (w ∩ v).filter (reaches γ i) =
      w.filter (reaches γ i) ∩ v.filter (reaches γ i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_inter]
    tauto
  unfold through
  rw [hd,hi]
  exact card_symmDiff _ _

theorem change_comp (γ : RootType) (w v : PPSet) (E : ILS) :
    change γ w (change γ v E) = change γ (w ∆ v) E := by
  simp only [change,List.mapIdx_mapIdx]
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i x
  have hp := through_symmDiff γ w v i
  simp only [Function.comp_apply,act]
  split_ifs <;> first | omega | simp

theorem change_pre (γ : RootType) (w : PPSet) (e : Fin 2) (E : ILS) :
    change γ w (E.innerPreTwist e) = (change γ w E).innerPreTwist e := by
  induction w using Finset.induction_on with
  | empty => rw [change_empty,change_empty]
  | @insert j w hn ih =>
    rw [change_insert hn,change_insert hn,ih]
    unfold ILS.innerPreTwist
    split
    · exact (ILS.flipFrom_twist ..).symm
    · rfl

private theorem pre_add (e f : Fin 2) (E : ILS) :
    (E.innerPreTwist f).innerPreTwist e = E.innerPreTwist (e+f) := by
  fin_cases e <;> fin_cases f <;> first | rfl | exact ILS.innerPreTwist_twice E 1

theorem transform_empty (γ : RootType) (E : ILS) : transform γ ∅ 0 E = E := by
  rw [transform,change_empty]
  rfl

theorem transform_comp (γ : RootType) (w v : PPSet) (e f : Fin 2) (E : ILS) :
    transform γ w e (transform γ v f E) = transform γ (w ∆ v) (e+f) E := by
  rw [transform,transform,change_pre,change_comp,pre_add]
  rfl

theorem transform_comm (γ : RootType) (w v : PPSet) (e f : Fin 2) (E : ILS) :
    transform γ w e (transform γ v f E) = transform γ v f (transform γ w e E) := by
  rw [transform_comp,transform_comp,symmDiff_comm,add_comm]

private theorem twice (e : Fin 2) : e+e = 0 := by fin_cases e <;> rfl

theorem transform_involutive (γ : RootType) (w : PPSet) (e : Fin 2) :
    Function.Involutive (transform γ w e) := by
  intro E
  rw [transform_comp,twice,show w ∆ w = ∅ from Finset.symmDiff_eq_empty.mpr rfl,transform_empty]

theorem transform_eq_iff (γ : RootType) (w v : PPSet) (e f : Fin 2) (E F : ILS) :
    transform γ w e E = transform γ v f F ↔ E = transform γ (w ∆ v) (e+f) F := by
  rw [← (transform_involutive γ w e).injective.eq_iff,
    transform_involutive γ w e E,transform_comp]

theorem transform_unmark (γ : RootType) (w : PPSet) (e : Fin 2) (E : ILS) :
    (transform γ w e E).unmark = E.unmark := by
  unfold transform ILS.innerPreTwist
  split
  · rw [ILS.unmark_twist _ (.inr rfl) (.inr rfl),change_unmark]
  · exact change_unmark ..

def transformRow (γ : RootType) (w : PPSet) (e : Fin 2) (i : ℕ) (x : ℤ × ℤ) : ℤ × ℤ :=
  let y := act (through γ w i) x
  if e = 1 then ILS.flipRow 0 i y else y

theorem transform_rows (γ : RootType) (w : PPSet) (e : Fin 2) (E : ILS) (i : ℕ) :
    (transform γ w e E).markedRows i = transformRow γ w e i (E.markedRows i) := by
  simp only [transform,transformRow,ILS.innerPreTwist]
  split
  · rw [← ILS.flipFrom_zero,ILS.flipFrom_markedRows,change_rows]
  · rw [change_rows]

def point (γ : RootType) (w : PPSet) (e : Fin 2) (x : MarkedPoint) : MarkedPoint :=
  ⟨fun i ↦ transformRow γ w e i (x.val i),by
    obtain ⟨_,E,rfl⟩ := x
    exact ⟨transform γ w e E,funext (transform_rows γ w e E)⟩⟩

theorem point_marked (γ : RootType) (w : PPSet) (e : Fin 2) (E : ILS) :
    point γ w e E.marked = (transform γ w e E).marked :=
  (Subtype.ext (funext (transform_rows γ w e E))).symm

theorem point_empty (γ : RootType) (x : MarkedPoint) : point γ ∅ 0 x = x := by
  obtain ⟨_,E,rfl⟩ := x
  change point γ ∅ 0 E.marked = _
  rw [point_marked,transform_empty]
  rfl

theorem point_comp (γ : RootType) (w v : PPSet) (e f : Fin 2) (x : MarkedPoint) :
    point γ w e (point γ v f x) = point γ (w ∆ v) (e+f) x := by
  obtain ⟨_,E,rfl⟩ := x
  change point γ w e (point γ v f E.marked) = point γ (w ∆ v) (e+f) E.marked
  rw [point_marked,point_marked,transform_comp,point_marked]

theorem point_involutive (γ : RootType) (w : PPSet) (e : Fin 2) :
    Function.Involutive (point γ w e) := by
  intro x
  rw [point_comp,twice,show w ∆ w = ∅ from Finset.symmDiff_eq_empty.mpr rfl,point_empty]

theorem point_eq_iff (γ : RootType) (w v : PPSet) (e f : Fin 2) (x y : MarkedPoint) :
    point γ w e x = point γ v f y ↔ x = point γ (w ∆ v) (e+f) y := by
  rw [← (point_involutive γ w e).injective.eq_iff,point_involutive γ w e x,point_comp]

theorem transform_marked_iff (γ : RootType) (w : PPSet) (e : Fin 2) (E F : ILS) :
    (transform γ w e E).marked = (transform γ w e F).marked ↔ E.marked = F.marked := by
  rw [← point_marked,← point_marked,(point_involutive γ w e).injective.eq_iff]

theorem transform_marked_eq_iff (γ : RootType) (w v : PPSet) (e f : Fin 2) (E F : ILS) :
    (transform γ w e E).marked = (transform γ v f F).marked ↔
      E.marked = (transform γ (w ∆ v) (e+f) F).marked := by
  rw [← point_marked,← point_marked,point_eq_iff,point_marked]

theorem point_forget (γ : RootType) (w : PPSet) (e : Fin 2) (x : MarkedPoint) :
    ILS.MarkedPoint.forget (point γ w e x) = ILS.MarkedPoint.forget x := by
  obtain ⟨_,E,rfl⟩ := x
  change ILS.MarkedPoint.forget (point γ w e E.marked) = ILS.MarkedPoint.forget E.marked
  rw [point_marked,ILS.forget_marked,ILS.forget_marked]
  funext i
  rw [ILS.signedRows,ILS.signedRows,transform_unmark]

/-- Apply the same transformation to every term without changing coefficients or order. -/
def onList (γ : RootType) (w : PPSet) (e : Fin 2) (L : ACResult) : ACResult :=
  L.map fun r ↦ (r.1,transform γ w e r.2)

theorem onList_empty (γ : RootType) (L : ACResult) : onList γ ∅ 0 L = L := by
  simp [onList,transform_empty]

theorem onList_comp (γ : RootType) (w v : PPSet) (e f : Fin 2) (L : ACResult) :
    onList γ w e (onList γ v f L) = onList γ (w ∆ v) (e+f) L := by
  simp [onList,Function.comp_def,transform_comp]

theorem onList_comm (γ : RootType) (w v : PPSet) (e f : Fin 2) (L : ACResult) :
    onList γ w e (onList γ v f L) = onList γ v f (onList γ w e L) := by
  rw [onList_comp,onList_comp,symmDiff_comm,add_comm]

theorem onList_involutive (γ : RootType) (w : PPSet) (e : Fin 2) :
    Function.Involutive (onList γ w e) := by
  intro L
  rw [onList_comp,twice,show w ∆ w = ∅ from Finset.symmDiff_eq_empty.mpr rfl,onList_empty]

theorem onList_eq_iff (γ : RootType) (w v : PPSet) (e f : Fin 2) (L R : ACResult) :
    onList γ w e L = onList γ v f R ↔ L = onList γ (w ∆ v) (e+f) R := by
  rw [← (onList_involutive γ w e).injective.eq_iff,onList_involutive γ w e L,onList_comp]

theorem onList_perm_iff (γ : RootType) (w v : PPSet) (e f : Fin 2) (L R : ACResult) :
    (onList γ w e L).Perm (onList γ v f R) ↔ L.Perm (onList γ (w ∆ v) (e+f) R) := by
  have hm {A B : ACResult} (h : A.Perm B) : (onList γ w e A).Perm (onList γ w e B) :=
    h.map _
  constructor
  · intro h
    have ht := hm h
    rwa [onList_involutive γ w e L,onList_comp] at ht
  · intro h
    have ht := hm h
    rwa [← onList_comp,onList_involutive γ w e (onList γ v f R)] at ht

theorem onList_forget (γ : RootType) (w : PPSet) (e : Fin 2) (L : ACResult) :
    (onList γ w e L).forgetMarks = L.forgetMarks := by
  simp [onList,ACResult.forgetMarks,Function.comp_def,transform_unmark]

/-- The action on the free integral module on marked points. -/
noncomputable def linear (γ : RootType) (w : PPSet) (e : Fin 2) :
    MarkedCycle →ₗ[ℤ] MarkedCycle :=
  Finsupp.lmapDomain ℤ ℤ (point γ w e)

theorem linear_single (γ : RootType) (w : PPSet) (e : Fin 2) (x : MarkedPoint) (c : ℤ) :
    linear γ w e (Finsupp.single x c) = Finsupp.single (point γ w e x) c := by
  rw [linear,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

theorem linear_generator (γ : RootType) (w : PPSet) (e : Fin 2) (E : ILS) :
    linear γ w e (MYD.generator E) = MYD.generator (transform γ w e E) := by
  rw [MYD.generator,linear_single,point_marked]
  rfl

theorem linear_empty (γ : RootType) : linear γ ∅ 0 = LinearMap.id := by
  apply MYD.ext_on_generators
  intro E
  rw [linear_generator,transform_empty]
  rfl

theorem linear_comp (γ : RootType) (w v : PPSet) (e f : Fin 2) :
    (linear γ w e).comp (linear γ v f) = linear γ (w ∆ v) (e+f) := by
  apply MYD.ext_on_generators
  intro E
  rw [LinearMap.comp_apply,linear_generator,linear_generator,transform_comp,linear_generator]

theorem linear_apply (γ : RootType) (w v : PPSet) (e f : Fin 2) (A : MarkedCycle) :
    linear γ w e (linear γ v f A) = linear γ (w ∆ v) (e+f) A := by
  rw [← LinearMap.comp_apply,linear_comp]

theorem linear_comm (γ : RootType) (w v : PPSet) (e f : Fin 2) :
    (linear γ w e).comp (linear γ v f) = (linear γ v f).comp (linear γ w e) := by
  rw [linear_comp,linear_comp,symmDiff_comm,add_comm]

theorem linear_involutive (γ : RootType) (w : PPSet) (e : Fin 2) :
    Function.Involutive (linear γ w e) := by
  intro A
  rw [linear_apply,twice,show w ∆ w = ∅ from Finset.symmDiff_eq_empty.mpr rfl,linear_empty]
  rfl

theorem linear_eq_iff (γ : RootType) (w v : PPSet) (e f : Fin 2) (A B : MarkedCycle) :
    linear γ w e A = linear γ v f B ↔ A = linear γ (w ∆ v) (e+f) B := by
  rw [← (linear_involutive γ w e).injective.eq_iff,linear_involutive γ w e A,linear_apply]

theorem linear_coeff (γ : RootType) (w : PPSet) (e : Fin 2) (A : MarkedCycle)
    (x : MarkedPoint) : linear γ w e A (point γ w e x) = A x :=
  Finsupp.mapDomain_apply_of_injective (point_involutive γ w e).injective A x

open scoped Classical in
theorem linear_support (γ : RootType) (w : PPSet) (e : Fin 2) (A : MarkedCycle) :
    (linear γ w e A).support = A.support.image (point γ w e) := by
  exact Finsupp.mapDomain_support_of_injective (point_involutive γ w e).injective A

theorem linear_forget (γ : RootType) (w : PPSet) (e : Fin 2) :
    MYD.forget.comp (linear γ w e) = MYD.forget := by
  apply MYD.ext_on_generators
  intro E
  rw [LinearMap.comp_apply,linear_generator,MYD.forget_generator,transform_unmark,
    MYD.forget_generator]

theorem realize (γ : RootType) (w : PPSet) (e : Fin 2) (L : ACResult) :
    (onList γ w e L).realize = linear γ w e L.realize := by
  induction L with
  | nil => exact (map_zero (linear γ w e)).symm
  | cons r L ih =>
    change Finsupp.single (transform γ w e r.2).marked r.1 + (onList γ w e L).realize =
      linear γ w e (Finsupp.single r.2.marked r.1 + ACResult.realize L)
    rw [ih,map_add,linear_single,point_marked]

theorem realize_eq_iff (γ : RootType) (w v : PPSet) (e f : Fin 2) (L R : ACResult) :
    (onList γ w e L).realize = (onList γ v f R).realize ↔
      L.realize = (onList γ (w ∆ v) (e+f) R).realize := by
  rw [realize,realize,linear_eq_iff,realize]

theorem point_comm (γ : RootType) (w v : PPSet) (e f : Fin 2) (x : MarkedPoint) :
    point γ w e (point γ v f x) = point γ v f (point γ w e x) := by
  rw [point_comp,point_comp,symmDiff_comm,add_comm]

/-- The full parameter group before any restriction to the choices for a particular shape. -/
@[ext] structure Parameter where
  mask : PPSet
  bit : Fin 2

instance : Zero Parameter := ⟨⟨∅,0⟩⟩
instance : Add Parameter := ⟨fun a b ↦ ⟨a.mask ∆ b.mask,a.bit + b.bit⟩⟩
instance : Neg Parameter := ⟨id⟩

instance : AddCommGroup Parameter where
  add_assoc a b c := Parameter.ext (symmDiff_assoc ..) (add_assoc ..)
  zero_add a := Parameter.ext (bot_symmDiff _) (zero_add _)
  add_zero a := Parameter.ext (symmDiff_bot _) (add_zero _)
  add_comm a b := Parameter.ext (symmDiff_comm ..) (add_comm ..)
  neg_add_cancel a := Parameter.ext (symmDiff_self _) (twice _)
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem Parameter.add_self (a : Parameter) : a + a = 0 := neg_add_cancel a

@[instance_reducible] def rowAction (γ : RootType) : AddAction Parameter ILS where
  vadd a E := transform γ a.mask a.bit E
  zero_vadd := transform_empty γ
  add_vadd a b E := (transform_comp γ a.mask b.mask a.bit b.bit E).symm

@[instance_reducible] def pointAction (γ : RootType) : AddAction Parameter MarkedPoint where
  vadd a x := point γ a.mask a.bit x
  zero_vadd := point_empty γ
  add_vadd a b x := (point_comp γ a.mask b.mask a.bit b.bit x).symm

@[instance_reducible] def listAction (γ : RootType) : AddAction Parameter ACResult where
  vadd a L := onList γ a.mask a.bit L
  zero_vadd := onList_empty γ
  add_vadd a b L := (onList_comp γ a.mask b.mask a.bit b.bit L).symm

@[instance_reducible] noncomputable def cycleAction (γ : RootType) :
    AddAction Parameter MarkedCycle where
  vadd a A := linear γ a.mask a.bit A
  zero_vadd A := by change linear γ ∅ 0 A = A; rw [linear_empty]; rfl
  add_vadd a b A := (linear_apply γ a.mask b.mask a.bit b.bit A).symm

end DualPart.Choice
