import CombUnipotent.MYD.ChoiceSearch

/-!
# A printable certificate for the reduced fixed-form test

The input guard checks the dual partition before computing a table.
The witnesses are represented by the same cell and twist records as
the full search, so they can be used without a choice of enumeration.
-/

namespace BMSZ.Construction.FixedAC

open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {A B : Parameter} {L : ACResult}

def admissible (xs : DualPart) (s : Kind) : Bool :=
  let γ := root s
  decide (quaternionic s = false ∧ xs.SortedGE ∧ (∀ x ∈ xs, 0 < x) ∧
    (∀ x ∈ xs, 0 < x → x % 2 = (oddRows γ).toNat) ∧
    (γ = .C → xs.length % 2 = 1) ∧ (γ = .D → xs.length % 2 = 0))

theorem admissible_iff (xs : DualPart) (s : Kind) :
    admissible xs s = true ↔ OrbitInput xs (root s) ∧ quaternionic s = false := by
  simp only [admissible,decide_eq_true_eq]
  exact ⟨fun ⟨hr,a,b,c,d,e⟩ ↦ ⟨⟨a,b,c,d,e⟩,hr⟩,
    fun ⟨h,hr⟩ ↦ ⟨hr,h.sorted,h.positive,h.parity,h.length_C,h.length_D⟩⟩

def record (t : PBP) (w : PPSet) (e : Fin 2) : Parameter :=
  ⟨t.γ,painting t.P,painting t.Q,w.sort (· ≤ ·),e⟩

theorem record_eq {a b : PBP} {w v : PPSet} {e f : Fin 2}
    (he : record a w e = record b v f) : a = b := by
  obtain ⟨hg,hp,hq,_⟩ := Parameter.mk.inj he
  exact PBP.ext'' hg (painting_injective hp) (painting_injective hq)

def runReduced (xs : DualPart) (s : Kind) (z : Signs) : Report :=
  if admissible xs s then
    match reduced xs s z with
    | none => .injective
    | some (a,b,w,e) => .collision (record a ∅ 0) (record b w e) (a.cycle ∅)
  else .invalid

theorem reduced_invalid (xs : DualPart) (s : Kind) (z : Signs) :
    runReduced xs s z = .invalid ↔ run xs s z = .invalid := by
  rw [run_invalid_iff,← admissible_iff,runReduced]
  cases admissible xs s <;> cases reduced xs s z <;> simp

theorem reduced_injective (xs : DualPart) (s : Kind) (z : Signs) :
    runReduced xs s z = .injective ↔ run xs s z = .injective := by
  by_cases hv : admissible xs s = true
  · obtain ⟨h,hr⟩ := (admissible_iff _ _).mp hv
    rw [runReduced,ite_eq_left hv,← reduced_none_iff h hr]
    cases reduced xs s z <;> simp
  · have hi := (run_invalid_iff xs s z).mpr (mt (admissible_iff _ _).mpr hv)
    rw [hi,(reduced_invalid _ _ _).mpr hi]

private theorem realize_record (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    {t : PBP} (ht : t ∈ specials xs s z) {w : PPSet} {e : Fin 2}
    (hw : (t,w) ∈ extended xs t.γ) (he : Choice.Allowed xs t.γ e) :
    ∃ a : Labels xs s z, describe h hr a = record t w e ∧
      ordinaryCycle h hr z a = ACResult.realize ((t.cycle w).pre e) := by
  obtain ⟨⟨hs,_⟩,hz⟩ := (mem_specials hr).mp ht
  let p : AtKind xs s z := ⟨⟨t,w,base_valid h hr ht,hw⟩,hs,hz⟩
  let i : Fin (twists xs s) := ⟨e.val,(allowed_iff hs).mp he⟩
  let u := nodeEquiv h hr z
  refine ⟨(u.symm p,i),?_,?_⟩
  · change record (u (u.symm p)).val.t (u (u.symm p)).val.w (i.castLE _) = _
    rw [u.apply_symm_apply]
    rfl
  · change (u (u.symm p)).val.cycle (i.castLE _) = _
    rw [u.apply_symm_apply]
    rfl

theorem reduced_collision (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hc : runReduced xs s z = .collision A B L) :
    A ≠ B ∧ A.selection = [] ∧ A.twist = 0 ∧
    ∃ a b : Labels xs s z, a ≠ b ∧ describe h hr a = A ∧ describe h hr b = B ∧
      ordinaryCycle h hr z a = L.realize ∧ ordinaryCycle h hr z b = L.realize := by
  rw [runReduced,ite_eq_left ((admissible_iff _ _).mpr ⟨h,hr⟩)] at hc
  have hs := reduced_spec h hr z
  cases hh : reduced xs s z with
  | none => rw [hh] at hc; contradiction
  | some r =>
    obtain ⟨t,u,w,e⟩ := r
    rw [hh] at hs hc
    cases hc
    obtain ⟨ht,hu,hn,hw,he,hp⟩ := hs
    have h0 : Choice.Allowed xs t.γ 0 := fun he ↦ (he rfl).elim
    obtain ⟨a,ha,ea⟩ := realize_record h hr ht ((mem_specials hr).mp ht).1.2 h0
    obtain ⟨b,hb,eb⟩ := realize_record h hr hu hw he
    have hne : record t ∅ 0 ≠ record u w e := fun he ↦ hn (record_eq he)
    rw [ACResult.pre_zero] at ea
    refine ⟨hne,by simp [record],rfl,a,b,?_,ha,hb,ea,eb.trans (ACResult.realize_perm hp).symm⟩
    intro eq
    subst b
    exact hne (ha.symm.trans hb)

theorem reduced_collision_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    (∃ A B L, runReduced xs s z = .collision A B L) ↔
      ¬Function.Injective (ordinaryCycle h hr z) := by
  rw [← run_injective_iff,← reduced_injective]
  have hn := mt (reduced_invalid xs s z).mp
    (mt (run_invalid_iff xs s z).mp (not_not.mpr ⟨h,hr⟩))
  cases he : runReduced xs s z with
  | invalid => exact (hn he).elim
  | injective => simp
  | collision a b L => exact iff_of_true ⟨a,b,L,rfl⟩ (by simp)

end BMSZ.Construction.FixedAC
