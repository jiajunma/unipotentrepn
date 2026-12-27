import CombUnipotent.Theory.InductionPureMass
import CombUnipotent.Theory.SplitMap

/-! # Recovering the first map of (9.5) from wavefront multiplicity one and the fine K-type -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [LocalAssumptions D] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}

/-- Finite-length character of the pure induced module, its additive
top cycle, and the occurrence of the fine type in a constituent.
No distinguished irreducible label is assumed. -/
structure Pure (b : BadModel D h L) (e : EvaluationData q) where
  gl : L.model.U → e.X
  occ : L.model.U → P.U →₀ ℕ
  effective : ∀ x i, P.b.irr.repr (e.first (gl x)) i = (occ x i : ℂ)
  Ω : Type
  cycles : P.U → Ω →₀ ℕ
  top : ∀ x i, i ∈ (occ x).support → cycles i ≠ 0
  geometric : ∀ x, ∃ o, (occ x).sum (fun i m ↦ m • cycles i) = PacketWeight.atom o
  fine : quaternionic s ∨ ∃ M : SplitX s (nb xs s), M ∈ D.splitCartans _ _ ∧
    ∃ view : P.U → M.target, ∀ p, ∃ i ∈ (occ (L.parameter p)).support,
      view i = M.X (SplitX.parameter h (Equiv.cast b.source p))

namespace Pure
variable {b : BadModel D h L} (p : Pure b e)

omit [LocalAssumptions D] in
theorem single (x : L.model.U) :
    ∃ i, p.occ x = PacketWeight.atom i ∧ ∃ o, p.cycles i = PacketWeight.atom o := by
  obtain ⟨o,ho⟩ := p.geometric x
  obtain ⟨i,h₁,h₂⟩ := pure_atom (p.top x) ho
  exact ⟨i,h₁,o,h₂⟩

def label (x : L.model.U) : P.U := (p.single x).choose

omit [LocalAssumptions D] in
theorem multiplicity (x : L.model.U) :
    p.occ x = PacketWeight.atom (p.label x) := (p.single x).choose_spec.1

omit [LocalAssumptions D] in
theorem image (x : L.model.U) : e.first (p.gl x) = P.b.irr (p.label x) := by
  apply P.b.irr.repr.injective
  ext i
  rw [p.effective,p.multiplicity,Module.Basis.repr_self,PacketWeight.atom]
  simp [Finsupp.single_apply]

omit [LocalAssumptions D] in
theorem factor : b.Factor p.label := by
  rcases p.fine with hq|⟨M,hM,f,hf⟩
  · exact Or.inl hq
  refine Or.inr ⟨M,hM,f,?_⟩
  intro t
  obtain ⟨i,hi,he⟩ := hf t
  have hi' : i = p.label (L.parameter t) := by simpa [p.multiplicity,PacketWeight.atom] using hi
  rwa [← hi']

theorem injective : Function.Injective p.label := (b.first p.factor).injective

end Pure

end Langlands

end BMSZ.Theory
