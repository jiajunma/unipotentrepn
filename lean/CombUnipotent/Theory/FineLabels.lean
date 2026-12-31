import CombUnipotent.Theory.InductionPureMass
import CombUnipotent.Theory.SplitMap

/-! # Count the fine constituents before asserting irreducibility in Counting 9.3 -/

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
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {b : BadModel D h L} {I : Type} {w : L.model.U → I →₀ ℕ}

/-- A bound on the eligible packet, and a family of compact types of
total multiplicity one on each induced object. No bound on the
length of that object or the number of its real wavefront orbits. -/
structure FinePacket (b : BadModel D h L) (w : L.model.U → I →₀ ℕ) where
  packet : Set I
  finite : Finite packet
  upper : Nat.card packet ≤ Nat.card (Bad.Paint (badDiagram h) s)
  lands : ∀ x i, i ∈ (w x).support → i ∈ packet
  degree : I → ℕ
  mass : ∀ x, (w x).sum (fun i m ↦ m * degree i) = 1
  fine : quaternionic s ∨ ∃ M : SplitX s (nb xs s), M ∈ D.splitCartans _ _ ∧
    ∃ view : I → M.target, ∀ u i, i ∈ (w (L.parameter u)).support → 0 < degree i →
      view i = M.X (SplitX.parameter h (Equiv.cast b.source u))

namespace FinePacket
variable (p : FinePacket b w)

omit hATranslation hAFiltration hAFamilies hACartans hVogan in
theorem exists_hit (x : L.model.U) :
    ∃ i ∈ (w x).support, 0 < p.degree i := by
  by_contra! h
  have hn := p.mass x
  have hz : (w x).sum (fun i m ↦ m * p.degree i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.eq_zero_of_le_zero (h i hi)]
  omega

def hit (x : L.model.U) : p.packet :=
  ⟨(p.exists_hit x).choose, p.lands _ _ (p.exists_hit x).choose_spec.1⟩

omit hATranslation hAFiltration hAFamilies hACartans hVogan in
theorem hit_spec (x : L.model.U) :
    (p.hit x).val ∈ (w x).support ∧ 0 < p.degree (p.hit x).val :=
  (p.exists_hit x).choose_spec

omit hATranslation hAFiltration hAFamilies hACartans hVogan in
theorem factors : b.Factor (fun x ↦ (p.hit x).val) := by
  rcases p.fine with hq|⟨M,hr,v,hv⟩
  · exact Or.inl hq
  exact Or.inr ⟨M,hr,v,fun u ↦ hv _ _ (p.hit_spec _).1 (p.hit_spec _).2⟩

theorem bijective : Function.Bijective p.hit := by
  let := p.finite
  apply b.prop_9_3 _ p.upper
  rcases p.factors with hq|⟨M,hr,v,hv⟩
  · exact Or.inl hq
  exact Or.inr ⟨M,hr,fun i ↦ v i.val,hv⟩

theorem positive {i : I} (hi : i ∈ p.packet) : 0 < p.degree i := by
  obtain ⟨x,hx⟩ := p.bijective.2 ⟨i,hi⟩
  simpa only [hx] using (p.hit_spec x).2

/-- The counting bound rules out every invisible constituent, including
one of smaller associated variety. -/
theorem single (x : L.model.U) : w x = PacketWeight.atom (p.hit x).val := by
  have hl : (w x).sum (fun _ m ↦ m) ≤ 1 := by
    apply le_trans _ (p.mass x).le
    exact Finset.sum_le_sum fun i hi ↦ Nat.le_mul_of_pos_right _ (p.positive (p.lands x i hi))
  have hp : 0 < (w x).sum (fun _ m ↦ m) :=
    Finset.sum_pos (fun i hi ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
      ⟨_,(p.hit_spec x).1⟩
  obtain ⟨j,hj⟩ := (Finsupp.sum_eq_one_iff (w x)).mp (le_antisymm hl hp)
  have he : (p.hit x).val = j := by simpa [hj] using (p.hit_spec x).1
  rw [he]
  exact hj

theorem degree_one (x : L.model.U) : p.degree (p.hit x).val = 1 := by
  have h := p.mass x
  rwa [p.single,PacketWeight.atom,Finsupp.sum_single_index (by simp),one_mul] at h

end FinePacket
end Langlands

end BMSZ.Theory
