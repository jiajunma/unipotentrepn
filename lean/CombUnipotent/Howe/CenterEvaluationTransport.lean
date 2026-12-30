import CombUnipotent.Howe.CenterMatrixTransport

/-!
# Change of Harish-Chandra chart with the indexed values fixed

The index type and its value function are unchanged. The algebra
element of each index moves by the isomorphism of the two real
presentations. Both triangular projections evaluate that element.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open GoodOscillator BMSZ.Howe.JointTest BMSZ.AC JAMS
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S A : ClassicalGroup} {B C : Type} [Ring B] [Ring C] [Algebra ℂ B] [Algebra ℂ C]
  {D : Directions S.G B} {E : Directions A.G C}
  (v : Realization S D) (w : Realization A E)
  {f : Family} (b : Adaptation S.space A.sig.dim f) (c : Adaptation A.space A.sig.dim f)

variable {Z : Type} (z : Center A.sig Z B) (T : Triangle v.tangent (A.sig.dim / 2))

def changeHarishChandra
    (hr : Set.range z.incl = (realInvariants v : Set B))
    (he : ∀ l : List ℂ, l.length = A.sig.dim / 2 → ∃ F : T.Evaluations l,
      (∀ z₀, F.forward (z.incl z₀) = z.eval l z₀) ∧
      (∀ z₀, F.backward (z.incl z₀) = z.eval (l.map Neg.neg) z₀)) :
    w.HarishChandra (changeIndex z (changeChart v w b c)) where
  toFullCenter := chartFullCenter w (changeChart_range v w b c z hr)
  roots := changeTriangle v w b c T
  evaluations l h := by
    obtain ⟨F,u,r⟩ := he l h
    let e := changeChart v w b c
    let k := changeChart_back v w b c
    refine ⟨F.transport e k,fun i ↦ ?_,fun i ↦ ?_⟩
    · exact (F.transport_forward e k _).trans (u i)
    exact (F.transport_backward e k _).trans (r i)

theorem family_alternating (s : Signature) (h : family s.kind ≠ .orthogonal) :
    family s.kind = .symplectic := by
  cases e : s.kind <;> simp [e,family] at h ⊢

theorem change_at_signature {s : Signature} (hs : s = A.sig)
    (hA : Nonempty (Adaptation A.space A.sig.dim (family A.sig.kind)))
    (Z : Type) (z : Center s Z B) (T : Triangle v.tangent (s.dim / 2))
    (hr : Set.range z.incl = (realInvariants v : Set B))
    (he : ∀ l : List ℂ, l.length = s.dim / 2 → ∃ F : T.Evaluations l,
      (∀ i, F.forward (z.incl i) = z.eval l i) ∧
      (∀ i, F.backward (z.incl i) = z.eval (l.map Neg.neg) i))
    (hn : if family s.kind = .orthogonal then
      ∃ o : Orthogonal S.space s.dim, OrthogonalChart o (skewElement v) T
    else
      ∃ u : Symplectic S.space s.dim, SymplecticChart u (skewElement v) T) :
    ∃ (e : B ≃ₐ[ℂ] C) (y : Center A.sig Z C) (H : w.HarishChandra y),
      y.incl = e ∘ z.incl ∧ y.value = z.value ∧ StandardCenter H := by
  subst s
  by_cases ho : family A.sig.kind = .orthogonal
  · rw [ho] at hA
    rw [ite_eq_left ho] at hn
    obtain ⟨c⟩ := hA
    obtain ⟨b,a⟩ := hn
    refine ⟨changeChart v w b c,_,changeHarishChandra v w b c z T hr he,rfl,rfl,?_,rfl⟩
    rw [NormalizedChart,ite_eq_left ho]
    exact ⟨c,changeTriangle_orthogonal v w T b c a⟩
  rw [family_alternating _ ho] at hA
  rw [ite_eq_right ho] at hn
  obtain ⟨c⟩ := hA
  obtain ⟨b,a⟩ := hn
  refine ⟨changeChart v w b c,_,changeHarishChandra v w b c z T hr he,rfl,rfl,?_,rfl⟩
  rw [NormalizedChart,ite_eq_right ho]
  exact ⟨c,changeTriangle_symplectic v w T b c a⟩

theorem StandardCenter.transport {z : Center S.sig Z B} {H : v.HarishChandra z}
    (h : StandardCenter H) (hs : S.sig = A.sig)
    (hA : Nonempty (Adaptation A.space A.sig.dim (family A.sig.kind))) :
    ∃ (e : B ≃ₐ[ℂ] C) (y : Center A.sig Z C) (H' : w.HarishChandra y),
      y.incl = e ∘ z.incl ∧ y.value = z.value ∧ StandardCenter H' :=
  change_at_signature v w hs hA Z z H.roots h.indices H.evaluations h.chart

end BMSZ.Theory.Paper.Howe
