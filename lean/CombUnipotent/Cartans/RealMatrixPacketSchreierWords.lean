import CombUnipotent.Cartans.RealMatrixPacketSchreier

/-! # Generating the required return tests without separate stabilizer data -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  (T : OrbitTable G) (σ : Representation ℂ T.ambient V)
  (b : Basis T.Space ℂ V) (r : T.C → ℕ)

/-- A test for each cross-group generator and each parameter. -/
def SchreierSigns (S : Set T.ambient) : Prop :=
  ∀ (i : T.C) (g : T.ambient), g ∈ S → ∀ x : (T.row i).line.Points,
    let k : T.stab i := (T.row i).line.factor g x
    ∃ w : List T.ambient, (∀ a ∈ w, a ∈ S) ∧ w.prod = k.val ∧
      T.wordValue σ b w (T.start i) = T.sign i k

def wordRules {S : Set T.ambient} (hS : Subgroup.closure S = ⊤)
    (hl : ∀ g ∈ S, T.TriangularAt σ b r g) (hs : T.SchreierSigns σ b S) :
    T.WordRules σ b r where
  steps := S
  generates := hS
  lower := hl
  tests i := (T.row i).line.schreier S
  covers i := (T.row i).line.schreier_generates hS
  signs i k hk := by
    obtain ⟨g,hg,x,hk⟩ := hk
    subst k
    exact hs i g hg x

theorem decomposition_of_schreier {S : Set T.ambient} (hS : Subgroup.closure S = ⊤)
    (hl : ∀ g ∈ S, T.TriangularAt σ b r g) (hs : T.SchreierSigns σ b S) :
    T.InducedDecomposition σ :=
  (T.wordRules σ b r hS hl hs).decomposition

theorem word_exists {W : Type} [Group W] [Finite W] {S : Set W} (hS : Subgroup.closure S = ⊤)
    (g : W) : ∃ w : List W, (∀ a ∈ w, a ∈ S) ∧ w.prod = g := by
  refine generators_induction hS (fun x ↦ ∃ w : List W, (∀ a ∈ w, a ∈ S) ∧ w.prod = x)
    ?_ ?_ ?_ g
  · exact fun a ha ↦ ⟨[a],by simp [ha]⟩
  · exact ⟨[],by simp⟩
  · rintro x y ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    refine ⟨u ++ v, ?_, List.prod_append⟩
    exact fun a ha ↦ (List.mem_append.mp ha).elim (hu _) (hv _)

variable {T σ b r} (D : T.GeneratorRules σ b r)

include D in
theorem GeneratorRules.signs {S : Set T.ambient} (hS : Subgroup.closure S = ⊤) :
    T.SchreierSigns σ b S := by
  intro i g _ x
  let k : T.stab i := (T.row i).line.factor g x
  obtain ⟨w,hw,he⟩ := word_exists hS k.val
  refine ⟨w,hw,he,?_⟩
  rw [T.word_value σ b r (S := S) (fun a _ ↦ D.triangular a) w hw, he]
  exact D.base_sign i k

theorem decomposition_iff_schreier [FiniteDimensional ℂ V] {S : Set T.ambient}
    (hS : Subgroup.closure S = ⊤) :
    T.InducedDecomposition σ ↔ ∃ (b : Basis T.Space ℂ V) (r : T.C → ℕ),
      (∀ g ∈ S, T.TriangularAt σ b r g) ∧ T.SchreierSigns σ b S := by
  constructor
  · intro h
    obtain ⟨b,r,⟨D⟩⟩ := (T.decomposition_iff_generators σ).mp h
    exact ⟨b,r,fun g _ ↦ D.triangular g,D.signs hS⟩
  · rintro ⟨b,r,hl,hs⟩
    exact T.decomposition_of_schreier σ b r hS hl hs

end BMSZ.Counting.Cartans.OrbitTable
