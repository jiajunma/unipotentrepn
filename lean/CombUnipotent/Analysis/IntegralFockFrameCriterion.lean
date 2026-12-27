import CombUnipotent.Analysis.IntegralFockFrameChange

/-! # The scalar criterion in any adapted frame -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.DualMotion
open Heisenberg RootDensity Two

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {s a : Signature} {t : G → Coord s.rank} {r : H → Coord a.rank} {l : ℕ}
  {X : Defining s t} {Y : Defining a r} (D : DualMotion X Y l)
  [IsTopologicalGroup G] [LocallyCompactSpace G] [IsTopologicalGroup H] [LocallyCompactSpace H]
  (hs : Function.Surjective X.data.rep) (ht : Function.Surjective Y.data.rep)
  (A : CompactLine X) (B : CompactLine Y)

include hs in
theorem scalar_iff :
    (∃ P : Oscillator (G × H) l, Nonempty (DualPair X Y P) ∧ Normalized P A B) ↔
      D.ScalarData A B := by
  rw [← D.normalized_iff hs]
  constructor
  · rintro ⟨P,⟨E⟩,he⟩
    obtain ⟨T,_,he₀,he₁⟩ := D.reframe E he
    exact ⟨transport T P,he₀,he₁⟩
  rintro ⟨P,hp,hp'⟩
  exact ⟨P,⟨⟨D.howe,D.basis,hp⟩⟩,hp'⟩

include D hs ht in
theorem equivalent {P Q : Oscillator (G × H) l} (E : DualPair X Y P) (E' : DualPair X Y Q)
    (hp : Normalized P A B) (hq : Normalized Q A B) :
    ∃ T : Implementer l, T.op (Vacuum.vector l) = Vacuum.vector l ∧
      ∀ g u, T.op ((P.atPoint g).op u) = (Q.atPoint g).op (T.op u) := by
  obtain ⟨T,hv,h₁,h₂⟩ := D.reframe E hp
  obtain ⟨T',hv',h₃,h₄⟩ := D.reframe E' hq
  refine ⟨T.trans T'.undo,?_,?_⟩
  · change T'.op.symm (T.op (Vacuum.vector l)) = _
    rw [hv,T'.op.symm_apply_eq.mpr hv'.symm]
  intro g u
  have eq := D.unique hs ht _ _ h₁ h₃ (fun _ ha _ hb ↦
    (h₂.value ha hb).trans (h₄.value ha hb).symm) g (T.op u)
  change T.op ((P.atPoint g).op (T.op.symm (T.op u))) =
    T'.op ((Q.atPoint g).op (T'.op.symm (T.op u))) at eq
  rw [T.op.symm_apply_apply] at eq
  exact T'.op.symm_apply_eq.mpr eq

end BMSZ.Analysis.Symplectic.DualMotion
