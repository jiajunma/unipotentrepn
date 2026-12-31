import CombUnipotent.Theory.StandardModels
import CombUnipotent.Theory.StandardLabels

/-! # The original parabolic outputs as representatives of every smooth action in (2.2) -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Paper
variable {G U V : Type} [Group G] {P : Action G → Prop} {π : U → Action G}
    {T : Tower} {s : Kind} {z : Signs} {S : Stage} {C : Charts T} {p : Position C S s z}
    {K : Set S.R} {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {cw : Set (Action (T.G s z))}

theorem Representatives.reindex (r : Representatives P π) (e : V ≃ U)
    (f : V → Action G) (h : ∀ x, π (e x) = f x) : Representatives P f where
  member x := h x ▸ r.member (e x)
  simple := r.simple
  onto X hx := by
    obtain ⟨u,hu⟩ := r.onto X hx
    obtain ⟨x,rfl⟩ := e.surjective u
    exact ⟨x,by rw [← h]; exact hu⟩
  separate x y m := by
    rw [← h,← h] at m
    exact e.injective (r.separate _ _ m)

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem Atlas.same (q : Atlas T s z cw) {a b : T.A} (ha : T.Irr s z a) (hb : b ∈ T.cw s z)
    (m : Nonempty (Action.Match (T.rep s z a) (T.rep s z b))) : a = b :=
  q.separate _ _ ha ⟨hb,TypeAPacket.matched_simple m.some ha.2⟩ m

theorem Atlas.induced (q : Atlas T s z cw) (r : p.Differentiated)
    (k : FullIdeal D p K) (f : V → T.A) (hf : ∀ x, f x ∈ T.cw s z)
    (e : V ≃ C.Unip S.rows s z)
    (he : ∀ x, Nonempty (Action.Match (T.rep s z (e x).val) (T.rep s z (f x)))) :
    Representatives (Special p cw K) (fun x ↦ T.rep s z (f x)) := by
  apply (other q r K).reindex (e.trans (k.classes r).symm)
  intro x
  exact congrArg (T.rep s z) (q.same (e x).property.irr (hf x) (he x))

end Paper

end BMSZ.Theory
