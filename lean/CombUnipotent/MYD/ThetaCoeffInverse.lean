import CombUnipotent.MYD.ThetaCoeffBD
import CombUnipotent.MYD.ThetaCoeffCM
import CombUnipotent.MYD.ThetaCoeffRestore

/-! # Recovering the only possible source at a fixed real form -/

namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
variable {γ : RootType} {E F G : ILS} {xs : DualPart} {w : Signs}

/-- The marking test in the genuine convention. The metaplectic exponent
uses the ordered source signature before any removal. -/
def Compatible (γ : RootType) (w : Signs) (E F : ILS) : Prop :=
  if γ = .C ∨ γ = .M then CMMarks (γ.cmExponent (intPair w)) E F
  else BDMarks γ (sig F.unmark) E F

/-- For B,D remove the head and undo T on the tail. For C,M undo T
first, then remove the head. -/
def inverseTail (γ : RootType) (w : Signs) (F : ILS) : ILS :=
  if γ = .C ∨ γ = .M then (F.charTwistCM (γ.cmExponent (intPair w))).tail
  else ILS.charTwistCM F.tail (bdExponent γ (sig F.unmark).1 (sig F.unmark).2)

theorem inverseTail_signed (γ : RootType) (w : Signs) (F : ILS) :
    (inverseTail γ w F).unmark = F.unmark.tail := by
  unfold inverseTail
  split <;> simp only [unmark_tail,unmark_T]

theorem inverseTail_typed (hf : Typed (ordinary γ) F) (w : Signs) :
    Typed (ordinary γ).dual (inverseTail γ w F) := by
  have tail {X : ILS} (h : Typed (ordinary γ) X) : Typed (ordinary γ).dual X.tail := by
    cases X with
    | nil => trivial
    | cons _ _ => exact h.2
  unfold inverseTail
  split
  · next hm =>
    exact tail (hf.charTwistCM (by rcases hm with rfl|rfl <;> decide) _)
  · next hn =>
    exact (tail hf).charTwistCM (by cases γ <;> simp_all [ordinary,BMSZ.Analysis.Kind.dual]) _

/-- Coordinates created by augmentation in B,D must have positive marks. -/
def HeadOK (γ : RootType) (F : ILS) : Prop :=
  γ = .C ∨ γ = .M ∨ mark F = intPair (hd F.unmark)

instance (γ : RootType) (F : ILS) : Decidable (HeadOK γ F) := by
  unfold HeadOK; infer_instance

instance (a : Signs) (G : ILS) : Decidable (Restorable a G) := by
  unfold Restorable; infer_instance

theorem compatible_iff :
    Compatible γ w E F ↔ HeadOK γ F ∧ CutMarks E (inverseTail γ w F) := by
  cases γ <;> simp [Compatible,HeadOK,inverseTail,CMMarks,BDMarks]

/-- Executable partial inverse. The only inputs are the target diagram
and the type and signature data. There is no search over cuts or markings. -/
def inverse? (γ : RootType) (w : Signs) (F : ILS) : Option ILS :=
  let G := inverseTail γ w F
  let a := w - sig G.unmark
  if HeadOK γ F ∧ sig G.unmark ≤ w ∧ Restorable a G then some (restore a G) else none

/-- The successful result has the exact source signature and moment descent. -/
theorem inverse_source (hp : xs.SortedGE) (hf : Typed (ordinary γ) F)
    (ht : HasShape F.unmark xs) (hw : RowOK (ordinary γ).dual w)
    (he : inverse? γ w F = some E) :
    generator E ∈ markedFibre (ordinary γ).dual (DualPart.momentDescent xs (w.1+w.2)) w := by
  unfold inverse? at he
  dsimp only at he
  split at he
  · next h =>
    cases Option.some.inj he
    refine restore_source hp (inverseTail_typed hf w) ?_ hw h.2.1 h.2.2
    rw [inverseTail_signed]
    intro i
    have hh := ht (i+1)
    rwa [get_tail,tail_cols,get_tail xs] at hh
  · contradiction

theorem inverse_iff (hs : sig E.unmark = w) :
    (∃ X, inverse? γ w F = some X ∧ E.marked = X.marked) ↔
      Descends F.unmark E.unmark ∧ Compatible γ w E F := by
  have hu := inverseTail_signed γ w F
  rw [compatible_iff]
  unfold inverse?
  dsimp only
  split
  · next h =>
    constructor
    · rintro ⟨X,hx,he⟩
      cases Option.some.inj hx
      obtain ⟨hc,hm⟩ := (restore_signed_iff (F := F) hu).mpr ⟨h.2.2,he⟩
      exact ⟨hc.descends,h.1,hm⟩
    · rintro ⟨hd,_,hm⟩
      have hr := (restore_signed_iff hu).mp ⟨hd.cut,hm⟩
      rw [hs,← hu] at hr
      exact ⟨_,rfl,hr.2⟩
  · next hn =>
    refine iff_of_false (by simp) ?_
    rintro ⟨hd,hh,hm⟩
    have hr := (restore_signed_iff hu).mp ⟨hd.cut,hm⟩
    have hl := le_of_add hd.cut.sign
    rw [hs,← hu] at hr hl
    exact hn ⟨hh,hl,hr.1⟩

/-- At fixed source signature even distinct markings on one signed orbit
cannot contribute to the same target. -/
theorem inverse_unique {D : ILS} (he : sig E.unmark = w) (hd : sig D.unmark = w)
    (h₁ : Descends F.unmark E.unmark ∧ Compatible γ w E F)
    (h₂ : Descends F.unmark D.unmark ∧ Compatible γ w D F) :
    E.marked = D.marked := by
  obtain ⟨X,hx,hxe⟩ := (inverse_iff he).mpr h₁
  obtain ⟨Y,hy,hye⟩ := (inverse_iff hd).mpr h₂
  cases Option.some.inj (hx.symm.trans hy)
  exact hxe.trans hye.symm

end BMSZ.Orbit.MYD.Theta
