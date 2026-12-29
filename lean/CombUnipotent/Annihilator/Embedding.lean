import CombUnipotent.Annihilator.Stability
import CombUnipotent.Cartans.RealParameterDoubleOrder

/-!
# Counting 4.8, 4.10, 4.12 and (4.17) using projective functors

These deductions take neither a Casian map nor a wall comparison as input.
The last one consumes the same double cell filtration as the original proof.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Representation Wall JInduction Relation
open scoped Classical

variable {G H I K V W : Type} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ H W} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W} {a : I → K} {D : Verma σ τ}

omit [Fintype G] in
theorem right_closed (k : K) : Closed σ τ c (right σ τ c k) :=
  ⟨fun _ hx _ h ↦ ReflTransGen.trans hx (left_both h), right_stable k⟩

namespace Projectives

variable (T : Projectives D ρ b c a)

include T in
theorem lemma_4_8 (k : K) (g : G) :
    ∀ x ∈ basal b (a ⁻¹' right σ τ c k), ρ g x ∈ basal b (a ⁻¹' right σ τ c k) :=
  T.stable (right_closed k) g

def realCut (k : K) :=
  ρ.subrepresentation (basal b (a ⁻¹' right σ τ c k)) (T.lemma_4_8 k)

include T in
theorem transport {i j : I} (h : reach ρ b i j) : both σ τ c (a i) (a j) :=
  minimal (T.lemma_4_8 (a i)) (show both σ τ c (a i) (a i) from .refl) h

include T in
theorem lemma_4_12 (i : I) :
    ∃! S : Set K, (∃ k, S = double σ τ c k) ∧
      ∀ j ∈ cell ρ b i, cell σ c (a j) ⊆ S := by
  refine ⟨double σ τ c (a i), ⟨⟨_,rfl⟩,?_⟩,?_⟩
  · intro j hj
    have he : a j ∈ double σ τ c (a i) := ⟨T.transport hj.1, T.transport hj.2⟩
    rw [← double_eq he]
    exact left_double
  · rintro _ ⟨⟨k,rfl⟩,hs⟩
    exact (double_eq (hs i ⟨.refl,.refl⟩ (show a i ∈ cell σ c (a i) from ⟨.refl,.refl⟩))).symm

variable [Finite I]

def prop_4_10 (k : K) : Copies (T.realCut k) (highest σ τ c k) :=
  T.restrict (right_closed k)

/-- Express the source by any equal basal subspace. This permits the
cell containment definition to be used without transporting functions. -/
def on_subspace (k : K) (L : Submodule ℂ V) (hl : ∀ g, ∀ x ∈ L, ρ g x ∈ L)
    (e : L = basal b (a ⁻¹' right σ τ c k)) :
    Copies (ρ.subrepresentation L hl) (highest σ τ c k) := by
  subst L
  exact T.prop_4_10 k

/-- The paper only requires the existence of a finite exponent. -/
theorem embedding (k : K) :
    ∃ E : Type, Finite E ∧ ∃ f : (T.realCut k).IntertwiningMap (Copies.power (highest σ τ c k) E),
      Function.Injective f :=
  ⟨(T.prop_4_10 k).E, inferInstance, (T.prop_4_10 k).embed, (T.prop_4_10 k).injective⟩

variable {N U : Type} [Fintype N] [AddCommGroup U] [Module ℂ U]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
  {δ : Representation ℂ G U}

/-- Passage to subquotients uses only semisimplicity for the finite group. -/
theorem to_highest (S : Resolution G N) {k : K} (C : Subquotient (T.realCut k) δ)
    {n : N} (h : S.mult δ n ≠ 0) : S.mult (highest σ τ c k) n ≠ 0 :=
  (T.prop_4_10 k).occurs S (C.occurs S h)

end Projectives

section Order

variable {N Ω U E J F C : Type} [Fintype N] [PartialOrder Ω] [Finite H] [Finite I]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ U] {δ : Representation ℂ G U} {u : Basis F ℂ U}
  {S : Resolution G N} {special : N → Prop} {family : N → Ω}
  {r : J → H × G} {π : Representation ℂ (H × G) W} {L : C → Type}
  {Q : C → FDRep ℂ (H × G)} {m : Basis (Σ z, L z) ℂ W}
  {d : ∀ z, Basis (L z) ℂ (Q z).V} [Fintype C] [∀ z, Fintype (L z)]
  {s : E → G} {j : I → Σ z, L z} {B : Verma (lhs π) (rhs π)}

/-- The one-sided family inequality. Apply it also to the weak dual when available. -/
theorem formula_4_17 (O : DoubleOrder S special family r π Q m d) (T : Projectives B ρ b m j)
    (gen : Subgroup.closure (Set.range s) = ⊤) (M : Slice s ρ δ b u)
    (n : N) (h : S.mult δ n ≠ 0) :
    family (O.label (j (M.embedding M.origin)).1) ≤ family n := by
  let k := j (M.embedding M.origin)
  let Z : Subquotient (T.realCut k) δ :=
    M.subquotient gen (T.lemma_4_8 k) (show both (lhs π) (rhs π) m k k from .refl)
  exact O.highest_bound k n (T.to_highest S Z h)

end Order

end BMSZ.Counting.Continuation.AV
