import CombUnipotent.Theory.BlockRelabel

/-! # Obtain composition series in the ordinary block from finite length -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
open Langlands (pull)
namespace CharacterSpace
variable {D : LocalData} [LocalAssumptions D] {T : Tower} {s : Kind} {z : Signs}
    {G : Type} [Group G] {A : CharacterSpace G} {I : Type} {b : A.Block I}
    {X Y : Action G} {f : G →* T.G s z} {u : Action (T.G s z)} {J : Set I} {a : T.A}

/-- A smooth block can be presented on a tower. Its objects are cut out
inside the smooth category. Stability is required only for closed kernels
and quotients, before taking a nilpotent orbit bound. -/
structure Block.Chart (D : LocalData) (b : A.Block I) (f : G →* T.G s z) where
  tower : T ∈ D.towers
  closed : A.ClosedUnderSubobjects
  objects : Set (Action G)
  cw : objects ⊆ A.cw
  exact : ∀ {U V W : Action G}, ShortExact U V W → V ∈ objects → U ∈ objects ∧ W ∈ objects
  present : ∀ X ∈ objects, ∃ a ∈ T.cw s z,
    Nonempty (Action.Match (pull f (T.rep s z a)) X)
  label : ∀ a, T.Irr s z a → pull f (T.rep s z a) ∈ objects →
    ∃ i, Nonempty (Action.Match (pull f (T.rep s z a)) (b.π i))

namespace Block.Chart
variable (c : b.Chart D f)

omit [LocalAssumptions D] in
theorem occurs {n : T.A →₀ ℕ} (h : T.Factors s z u n) (m : Action.Match (pull f u) X)
    (hx : X ∈ c.objects) (a : T.A) (ha : a ∈ n.support) :
    pull f (T.rep s z a) ∈ c.objects := by
  induction h generalizing X with
  | zero => simp at ha
  | @step x v w i hi e _ ih =>
    obtain ⟨hu,hv⟩ := c.exact ((pullExact f e).across m (.refl _)) hx
    by_cases he : i = a
    · exact he ▸ hv
    apply ih (.refl _) hu
    simpa [PacketWeight.atom,Finsupp.mem_support_iff,he] using ha

theorem filtration (hx : X ∈ c.objects) : ∃ w, A.Filtration b.π X w := by
  obtain ⟨a,ha,⟨m⟩⟩ := c.present _ hx
  obtain ⟨n,hn⟩ := Tower.factors_of_series (LocalAssumptions.finiteLength T c.tower s z a ha)
  have h (i : T.A) (hi : T.Irr s z i) (hn' : i ∈ n.support) :
      ∃ j ∈ (Set.univ : Set I), Nonempty (Action.Match (pull f (T.rep s z i)) (b.π j)) := by
    obtain ⟨j,hj⟩ := c.label _ hi (c.occurs hn m hx i hn')
    exact ⟨j,Set.mem_univ _,hj⟩
  obtain ⟨w,hw,_⟩ := Block.relabel hn c.closed h m (c.cw hx)
  exact ⟨w,hw⟩

end Block.Chart
end CharacterSpace

end BMSZ.Theory
