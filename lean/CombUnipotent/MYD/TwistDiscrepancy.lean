import CombUnipotent.MYD.TwistRows
import CombUnipotent.MYD.IntegralBranches

/-! # The effect of an extra character in formula (11.10)

In the final marked diagram the extra character acts at lengths congruent
to three modulo four. On the support of an actual cycle this action can
fix the sum only if it fixes every point.
-/

namespace ILS
open BMSZ.Orbit.SYD

/-- The character on the intermediate diagram after one more augmentation. -/
def extraRow (i : ℕ) (z : ℤ × ℤ) : ℤ × ℤ :=
  if (i + 1) % 4 = 3 then (-z.1, -z.2) else z

def extra (E : ILS) : ILS := E.mapIdx extraRow

theorem extra_augment (z : ℤ × ℤ) (E : ILS) (j : ℤ) :
    extra (z :: E.charTwistCM j) = z :: E.charTwistCM (j + 1) := by
  simp only [extra, charTwistCM, List.mapIdx_cons, List.mapIdx_mapIdx]
  refine congrArg (List.cons z) ?_
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i x
  simp only [Function.comp_apply, extraRow, charTwistCMRow]
  split_ifs <;> first | rfl | omega | simp

theorem extra_twist (E : ILS) (a b : ℤ) :
    (E.twistBD a b).extra = E.extra.twistBD a b := by
  simp only [extra, twistBD, List.mapIdx_mapIdx]
  apply congrArg (fun f ↦ E.mapIdx f)
  funext i z
  simp only [Function.comp_apply, extraRow, twistBDRow]
  split_ifs <;> simp

theorem markedRows_extra (E : ILS) (i : ℕ) :
    E.extra.markedRows i = extraRow i (E.markedRows i) := by
  simp only [markedRows, extra, List.getD, List.getElem?_mapIdx]
  cases E[i]? with
  | some z => rfl
  | none => simp [extraRow]

/-- The same operation on row functions, independent of trailing zero pairs. -/
def extraPoint (x : MarkedPoint) : MarkedPoint :=
  ⟨fun i ↦ extraRow i (x.val i), by
    obtain ⟨f,E,rfl⟩ := x
    exact ⟨E.extra, funext E.markedRows_extra⟩⟩

theorem extra_marked (E : ILS) : extraPoint E.marked = E.extra.marked :=
  (Subtype.ext (funext E.markedRows_extra)).symm

theorem extra_involutive : Function.Involutive extraPoint := by
  intro x
  apply Subtype.ext
  funext i
  change extraRow i (extraRow i (x.val i)) = x.val i
  unfold extraRow
  split <;> simp

theorem extra_forget (x : MarkedPoint) : MarkedPoint.forget (extraPoint x) = MarkedPoint.forget x := by
  funext i
  change absPair (extraRow i (x.val i)) = absPair (x.val i)
  unfold extraRow
  split <;> simp [absPair]

end ILS

namespace ACResult
open ILS

def extra (L : ACResult) : ACResult := L.map fun r ↦ (r.1, r.2.extra)

theorem realize_extra (L : ACResult) :
    L.extra.realize = Finsupp.mapDomain extraPoint L.realize := by
  induction L with
  | nil => exact Finsupp.mapDomain_zero.symm
  | cons r L ih =>
    change Finsupp.single (ILS.marked r.2.extra) r.1 + realize (extra L) =
      Finsupp.mapDomain extraPoint (Finsupp.single r.2.marked r.1 + realize L)
    rw [ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single, extra_marked]

theorem extra_fixed_iff {L : ACResult} (hl : L.IsMultiplicityFree) :
    Finsupp.mapDomain extraPoint L.realize = L.realize ↔
      ∀ x ∈ L.realize.support, extraPoint x = x := by
  constructor
  · intro he x hx
    have hm := Finsupp.mapDomain_apply_of_injective extra_involutive.injective L.realize x
    rw [he] at hm
    exact support_inj hl (show extraPoint x ∈ L.realize.support by
      rw [Finsupp.mem_support_iff,hm]
      exact Finsupp.mem_support_iff.mp hx) hx (extra_forget x)
  · intro hf
    exact (Finsupp.mapDomain_congr rfl hf).trans Finsupp.mapDomain_id

end ACResult

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {γ : RootType} {E : ILS} {τ : PBP} {w : PPSet}

/-- A shape criterion for one marked diagram. Index zero means row length one. -/
theorem IsDiagram.extra_iff (hd : IsDiagram dp γ E) :
    ILS.extraPoint E.marked = E.marked ↔
      NoThirdRows (bvCols dp γ) := by
  have hc (i : ℕ) :
      (E.markedRows i).1.natAbs + (E.markedRows i).2.natAbs =
      (bvCols dp γ).getD i 0 - (bvCols dp γ).getD (i + 1) 0 := by
    have h := SYD.row_count E.unmark i
    rw [hd.shape i, hd.shape (i+1)] at h
    rw [← h, ← show E.signedRows i = SYD.value E.unmark i from rfl, ILS.signedRows_eq]
  rw [ILS.extra_marked, ILS.marked_eq]
  simp only [ILS.markedRows_extra, ILS.extraRow]
  constructor
  · intro h i hi
    have he := h i
    rw [ite_eq_left hi, Prod.ext_iff] at he
    rw [← hc]
    dsimp at he
    omega
  · intro h i
    split
    · next hi =>
      have := (hc i).trans (h i hi)
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · rfl

theorem extra_cycle_iff (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    Finsupp.mapDomain ILS.extraPoint (τ.cycle w).realize = (τ.cycle w).realize ↔
      NoThirdRows (bvCols dp γ) := by
  obtain ⟨hn,hf⟩ := cycle_nonzero h ht
  rw [ACResult.extra_fixed_iff hf]
  constructor
  · intro he
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hn
    exact (cycle_diagram h ht hr).extra_iff.mp
      (he _ ((ACResult.mem_realize hf.1 _).mpr ⟨r,hr,rfl⟩))
  · intro he x hx
    obtain ⟨r,hr,rfl⟩ := (ACResult.mem_realize hf.1 x).mp hx
    exact (cycle_diagram h ht hr).extra_iff.mpr he

/-- If there is a row of the indicated length, the two supports are disjoint. -/
theorem extra_disjoint (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ)
    (hn : ¬NoThirdRows (bvCols dp γ)) :
    Disjoint (τ.cycle w).realize.support
      (Finsupp.mapDomain ILS.extraPoint (τ.cycle w).realize).support := by
  have hf := τ.cycle_multiplicity w
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' : ILS.extraPoint x ∈ (τ.cycle w).realize.support := by
    have he := Finsupp.mapDomain_apply_of_injective ILS.extra_involutive.injective
      (τ.cycle w).realize (ILS.extraPoint x)
    rw [ILS.extra_involutive x] at he
    rw [Finsupp.mem_support_iff, ← he]
    exact Finsupp.mem_support_iff.mp hy
  have hfix := ACResult.support_inj hf hx' hx (ILS.extra_forget x)
  obtain ⟨r,hr,rfl⟩ := (ACResult.mem_realize hf.1 x).mp hx
  exact hn ((cycle_diagram h ht hr).extra_iff.mp hfix)

end DualPart
