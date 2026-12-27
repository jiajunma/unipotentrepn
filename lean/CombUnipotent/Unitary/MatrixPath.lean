import CombUnipotent.Unitary.UnitaryFamily

/-! # A whole chain of ordinary tensors with one matrix per group -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD

variable {t : PUP} {F E : SYD} {c : Bool} {xs : DualPart} {cv : Bool}

namespace Family
variable {A : Family} {a : ℕ}

theorem adjacent (A : Family) (hc : t.shape.colLens = a::xs)
    (x : A.Mat t) (y : A.Mat t.descend) :
    Moment.Hit c (A.space t) (A.space t.descend) x.op y.op ↔
      Moment.Incident c a xs (A.read x) (A.read y) := by
  have h' : t.descend.shape.colLens = xs :=
    (shift_cols t.shape).trans (congrArg List.tail hc)
  rw [Moment.incident_iff,and_iff_right ((A.columns x).trans hc)]
  change _ ↔ Profile.source c (x.self.read t.shape.colLens.length) =
    y.self.read t.descend.shape.colLens.length
  rw [hc,h']
  exact Moment.hit_iff c x.self y.self (hc ▸ x.shape) (h' ▸ y.shape)

/-- The two edges incident to any inner vertex use the very same matrix.
No change of representative at that vertex is allowed. -/
inductive Chain (A : Family) (c : Bool) : (t : PUP) → A.Mat t → Prop
  | base {t : PUP} {x : A.Mat t} (he : t.shape.colLens = []) : Chain A c t x
  | step {t : PUP} {x : A.Mat t} {y : A.Mat t.descend} (hs : t.shape.colLens ≠ [])
      (hz : Moment.Hit c (A.space t) (A.space t.descend) x.op y.op)
      (down : Chain A c t.descend y) : Chain A c t x

theorem Chain.path {x : A.Mat t} (h : A.Chain c t x) : Path c t (A.read x) := by
  induction h with
  | @base t x he =>
    have hr : A.read x = [] := by
      have hh := (A.columns x).trans he
      cases H : A.read x <;> simp_all [cols]
    rw [hr]
    exact .base he
  | @step t x y hs hz _ ih =>
    cases hc : t.shape.colLens with
    | nil => exact (hs hc).elim
    | cons a xs => exact .step hc (A.signatures x) ((A.adjacent hc x y).mp hz) ih

theorem chain_of_path (A : Family) (h : Path c t F) :
    ∀ x : A.Mat t, A.read x = F → A.Chain c t x := by
  induction h with
  | base he => exact fun _ _ ↦ .base he
  | @step t a xs F E hc _ hi ht ih =>
    intro x hx
    obtain ⟨y,hy⟩ := A.realizes ht
    refine .step (by simp [hc]) ((A.adjacent hc x y).mpr ?_) (ih y hy)
    rw [hx,hy]
    exact hi

theorem chain_iff (A : Family) (x : A.Mat t) :
    A.Chain c t x ↔ Path c t (A.read x) :=
  ⟨Chain.path,fun h ↦ A.chain_of_path h x rfl⟩

theorem corrected (A : Family) (x : A.Mat t) :
    A.Chain true t x ↔ A.read x = t.signData := (A.chain_iff x).trans corrected_path

theorem exists_chain (A : Family) (t : PUP) : ∃ x, A.Chain true t x := by
  obtain ⟨x,hx⟩ := A.matrix t
  exact ⟨x,(A.corrected x).mpr hx⟩

theorem same_class {x y : A.Mat t} (hx : A.Chain c t x) (hy : A.Chain c t y) :
    x.orbit = y.orbit :=
  Quotient.sound ((Representative.relation x y).mpr
    (Subtype.ext (Subtype.ext (hx.path.unique hy.path))))

theorem printed (A : Family) (t : PUP) :
    (∃ x, A.Chain false t x) ↔ ∀ i, Profile.Room t.signData i := by
  rw [← printed_path]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,hx.path,fun _ h ↦ h.unique hx.path⟩
  · rintro ⟨F,h,_⟩
    obtain ⟨x,hx⟩ := A.realizes h
    exact ⟨x,A.chain_of_path h _ hx⟩

end Family

end BMSZ.TypeA.Induction
