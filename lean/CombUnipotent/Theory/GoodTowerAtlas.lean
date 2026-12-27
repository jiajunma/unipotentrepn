import CombUnipotent.Theory.TypeAPacketMatch

/-! # Representatives of the smooth category in a Howe tower -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {G α : Type} [Group G] {X Y : Action G}

/-- The chosen representatives of all Casselman--Wallach modules,
including reducible or zero full lifts. -/
structure Representatives (P : α → Action G) (I : Set α) where
  cw : Set (Action G)
  member : ∀ a ∈ I, P a ∈ cw
  complete : ∀ X ∈ cw, ∃ a ∈ I, Nonempty (Action.Match X (P a))
  separate : ∀ a ∈ I, ∀ b ∈ I, Nonempty (Action.Match (P a) (P b)) → a = b

abbrev Atlas (T : Tower) := ∀ s z, Representatives (T.rep s z) (T.cw s z)

theorem complete {T : Tower} (A : Atlas T) (s : Kind) (z : Signs) :
    ∀ X ∈ (A s z).cw, X.Simple →
      ∃ a ∈ T.cw s z, Nonempty (Action.Match X (T.rep s z a)) :=
  fun X hx _ ↦ (A s z).complete X hx

def equivalence (m : Action.Match X Y) : X.V ≃L[ℂ] Y.V := by
  let e := LinearEquiv.ofBijective m.f.toLinearMap ⟨m.top.injective,m.onto⟩
  have hc : Continuous e.symm := by
    rw [m.top.continuous_iff]
    change Continuous (e ∘ e.symm)
    simp only [Function.comp_def,e.apply_symm_apply]
    exact continuous_id
  exact ⟨e,m.f.continuous,hc⟩

theorem intertwines (m : Action.Match X Y) (g : G) (v : X.V) :
    equivalence m (X.act g v) = Y.act g (equivalence m v) :=
  m.intertwines g v

def matchOfEquiv (i : X.V ≃L[ℂ] Y.V)
    (hi : ∀ g v, i (X.act g v) = Y.act g (i v)) : Action.Match X Y :=
  ⟨i.toContinuousLinearMap,hi,i.toHomeomorph.isEmbedding,i.surjective⟩

namespace Representatives
variable {P : α → Action G} {I : Set α} (A : Representatives P I) (h : X ∈ A.cw)

def label (h : X ∈ A.cw) : α := (A.complete X h).choose

theorem valid : A.label h ∈ I := (A.complete X h).choose_spec.1

def comparison (h : X ∈ A.cw) : Action.Match X (P (A.label h)) :=
  (A.complete X h).choose_spec.2.some

theorem unique (a : α) (ha : a ∈ I) (m : Action.Match X (P a)) : A.label h = a :=
  A.separate _ (A.valid h) _ ha ⟨TypeAPacket.compose (TypeAPacket.inverse (A.comparison h)) m⟩

end Representatives

end BMSZ.Theory.GoodTower
