import CombUnipotent.AC.SymbolOperator

/-! # Lift symbols from homogeneous filtered operators without localizing the filtered algebra -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

variable {B : Type} [CommRing B] [Module B F.Gr] [Module B G.Gr]

/-- The action on one term of a representative of degree r. -/
structure Operator (F : Levels k X) (r : ℤ) where
  op : End k X
  raises : ∀ n x, x ∈ F.piece n → op x ∈ F.piece (n+r)

variable {r : ℤ}

def Operator.lift (a : Operator F r) : End k F.rees where
  toFun x := ⟨fun n ↦ a.op (x.val (n-r)),by
    refine ⟨fun n ↦ ?_,(x.prop.2.image (fun j ↦ j+r)).subset ?_⟩
    · simpa only [sub_add_cancel] using a.raises (n-r) _ (x.prop.1 _)
    exact fun n hn ↦ ⟨n-r,fun h ↦ hn ((congrArg a.op h).trans (map_zero _)),sub_add_cancel _ _⟩⟩
  map_add' x y := Subtype.ext <| funext fun n ↦ map_add a.op (x.val (n-r)) (y.val (n-r))
  map_smul' c x := Subtype.ext <| funext fun n ↦ map_smul a.op c (x.val (n-r))

theorem Operator.lift_shift (a : Operator F r) (x) :
    a.lift (F.shift x) = F.shift (a.lift x) := by
  apply Subtype.ext
  funext n
  change a.op (x.val (n-r-1)) = a.op (x.val (n-1-r))
  rw [show n-r-1 = n-1-r by omega]

namespace Arrow

variable (d : Arrow F G)

/-- A homogeneous symbol acts by the operators on the original terms
followed by passing to the indicated graded pieces. -/
def Homogeneous (b : B) : Prop :=
  ∃ (r : ℤ) (u : Operator F r) (v : Operator G r),
    (∀ x, d.base (u.op x) = v.op (d.base x)) ∧
    (∀ x, F.symbol (u.lift x) = b • F.symbol x) ∧
    ∀ x, G.symbol (v.lift x) = b • G.symbol x

variable (B) in
def liftable : AddSubmonoid B where
  carrier := {b | Nonempty (d.Lifts b)}
  zero_mem' := ⟨⟨0,0,by simp,by simp,by simp,by simp,by simp⟩⟩
  add_mem' := by
    rintro b c ⟨u⟩ ⟨v⟩
    refine ⟨u.left + v.left,u.right + v.right,?_,?_,?_,?_,?_⟩
    · intro x
      rw [LinearMap.add_apply,u.left_shift,v.left_shift,LinearMap.add_apply,map_add]
    · intro x
      rw [LinearMap.add_apply,u.right_shift,v.right_shift,LinearMap.add_apply,map_add]
    · intro x
      rw [LinearMap.add_apply,map_add,u.commute,v.commute,LinearMap.add_apply]
    · intro x
      rw [LinearMap.add_apply,map_add,u.left_symbol,v.left_symbol,add_smul]
    intro x
    rw [LinearMap.add_apply,map_add,u.right_symbol,v.right_symbol,add_smul]

theorem lifts_of_homogeneous {b : B} (h : d.Homogeneous b) : Nonempty (d.Lifts b) := by
  obtain ⟨r,u,v,hc,hu,hv⟩ := h
  exact ⟨u.lift,v.lift,u.lift_shift,v.lift_shift,
    fun x ↦ Subtype.ext <| funext fun n ↦ hc (x.val (n-r)),hu,hv⟩

/-- Elements of an associated graded ring are finite sums of
homogeneous classes. A commuting representative of each suffices. -/
theorem lifts_of_spanning (h : AddSubmonoid.closure {b : B | d.Homogeneous b} = ⊤)
    (b : B) : Nonempty (d.Lifts b) := by
  have hl : AddSubmonoid.closure {b : B | d.Homogeneous b} ≤ d.liftable B :=
    AddSubmonoid.closure_le.mpr fun _ hx ↦ d.lifts_of_homogeneous hx
  rw [h] at hl
  exact hl (AddSubmonoid.mem_top b)

end Arrow

end BMSZ.AC.Filtered
