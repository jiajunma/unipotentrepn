import CombUnipotent.Theory.Mixed
import CombUnipotent.Theory.TypeAScoped

/-! # Apply the GL classification to the first arrow of the mixed reduction square -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
    {s : Kind} {xs : DualPart} {h : DualOrbit xs (root s)}
    {L : A.Linear} {B R S : Type}

/-- Check that the GL model actually has the required rows and field.
Its parametrization will be obtained from Theorem 2.12. -/
structure BadModel (D : LocalData) (h : DualOrbit xs (root s)) (L : A.Linear) : Prop where
  member : A.Problem.linear L ∈ D.typeA
  rows : L.rows = bad xs s
  field : L.quaternionic = quaternionic s

namespace BadModel
variable (m : BadModel D h L)

omit hATranslation hAFiltration hAFamilies hACartans hVogan in
include m in
theorem source :
    A.Paint L.quaternionic (diagram L.rows L.sorted) = Bad.PAP (badDiagram h) s := by
  rw [m.field,show diagram L.rows L.sorted = badDiagram h by
    unfold badDiagram
    congr 1
    exact m.rows]
  unfold A.Paint Bad.PAP Bad.free
  cases quaternionic s <;> rfl

def gl : L.model.U ≃ Bad.PAP (badDiagram h) s :=
  (Equiv.ofBijective L.parameter (A.Linear.thm_2_12 m.member)).symm.trans (Equiv.cast m.source)

theorem gl_apply (u : A.Paint L.quaternionic (diagram L.rows L.sorted)) :
    m.gl (L.parameter u) = (Equiv.cast m.source) u := by
  let e := Equiv.ofBijective L.parameter (A.Linear.thm_2_12 m.member)
  exact congrArg (Equiv.cast m.source) (e.symm_apply_apply u)

/-- Compatibility with the fine K-type subquotient is a representation
statement. This condition supplies no injectivity on either painting set. -/
def Factor (small : L.model.U → B) : Prop :=
  quaternionic s ∨ ∃ M : SplitX s (nb xs s), M ∈ D.splitCartans _ _ ∧
    ∃ view : B → M.target, ∀ u, view (small (L.parameter u)) =
      M.X (SplitX.parameter h (Equiv.cast m.source u))

theorem first {small : L.model.U → B} (hf : m.Factor small) :
    FirstMap h m.gl small := by
  rcases hf with hq|⟨M,hM,v,hv⟩
  · exact Or.inl hq
  right
  refine ⟨_,M.target,SplitX.parameter h,v,M.X,SplitX.parameter_injective h,
    LocalData.splitVogan M hM,?_⟩
  intro x
  obtain ⟨u,rfl⟩ := (A.Linear.thm_2_12 m.member).2 x
  rw [m.gl_apply,hv u]

theorem prop_9_3 [Finite B] {small : L.model.U → B} (hf : m.Factor small)
    (upper : Nat.card B ≤ Nat.card (Bad.Paint (badDiagram h) s)) :
    Function.Bijective small :=
  Counting.prop_9_3 h small (m.first hf).injective (Nat.card_congr m.gl) upper

end BadModel

end BMSZ.Theory
