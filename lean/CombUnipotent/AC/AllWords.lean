import CombUnipotent.AC.ShortAction
import CombUnipotent.AC.OperatorGrowth

/-! # An operator killing all words applied to one good filtration layer vanishes -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

open UniversalEnvelopingAlgebra

variable {r : ℕ} {f : Fin r → matrixLie Q}

/-- The largest subspace in the operator kernel stable under all the letters. -/
def allWords (M : HC s X) (f : Fin r → matrixLie Q) (u : algebra Q) :
    Submodule ℂ X :=
  ⨅ l : List (Fin r),
    LinearMap.ker ((M.fibre.d u).comp (M.fibre.d (AV.word (letters f) l)))

theorem allWords_iff {u : algebra Q} {x : X} :
    x ∈ allWords M f u ↔
      ∀ l, M.fibre.d u (M.fibre.d (AV.word (letters f) l) x) = 0 := by
  simp only [allWords,Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

theorem allWords_stable (hf : Submodule.span ℂ (Set.range f) = ⊤)
    {u : algebra Q} {x : X} (hx : x ∈ allWords M f u) (a : matrixLie Q) :
    M.D a x ∈ allWords M f u := by
  have h : Submodule.span ℂ (Set.range (letters f)) ≤
      (allWords M f u).comap (atVector M x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply allWords_iff.mpr
    intro l
    have he := allWords_iff.mp hx (l ++ [i])
    rw [AV.word,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,
      map_mul] at he
    exact he
  have he := h (spans_letters hf a)
  change M.fibre.d (ι ℂ a) x ∈ allWords M f u at he
  rw [M.generator] at he
  exact he

theorem annihilates [FiniteDimensional ℂ V] (hf : Submodule.span ℂ (Set.range f) = ⊤)
    (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {b : ℕ} (hb : F.Generated b)
    {u : algebra Q} (hu : F.space b ≤ allWords M f u) : u ∈ M.fibre.ann := by
  have hh (n : ℕ) : F.space n ≤ allWords M f u := by
    induction n with
    | zero => rw [F.start]; exact bot_le
    | succ n ih =>
      by_cases hn : n+1 ≤ b
      · exact (F.mono hn).trans hu
      refine (hb n (by omega)).trans (sup_le ih (Submodule.span_le.mpr ?_))
      rintro _ ⟨v,y,hy,rfl⟩
      rw [ha]
      exact allWords_stable hf (ih hy) (HC.direction Q v)
  apply mem.mpr
  intro x
  obtain ⟨n,hn⟩ := hF.exhaustive x
  have he := allWords_iff.mp (hh n hn) []
  rw [AV.word,List.map_nil,List.prod_nil,map_one] at he
  exact he

variable [FiniteDimensional ℂ V]

theorem word_layer (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    {b : ℕ} {x : X} (hx : x ∈ F.space b) (l : List (Fin r)) :
    atVector M x (AV.word (letters f) l) ∈ F.space (b+l.length) := by
  induction l with
  | nil => simpa only [AV.word,List.map_nil,List.prod_nil,List.length_nil,at_one,
      add_zero] using hx
  | cons i l ih =>
    rw [List.length_cons,← add_assoc,AV.word_cons,at_mul]
    exact order_one hF ha ((AV.enveloping (matrixLie Q)).gen (f i)).prop ih

end BMSZ.AC.Growth
