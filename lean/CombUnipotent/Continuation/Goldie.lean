import CombUnipotent.Continuation.Graph

/-! # Goldie rank coordinates and the special representation in Lemma 3.36 -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

variable {J I : Type} {r : J → G} {χ : G →* ℂ} {ρ : Representation ℂ G V}
  {W L : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ G W}
  {M : Graph r χ ρ I}

/-- The input of Propositions 3.22 and 3.24. Vectors of the double cell
map to nonzero scalar multiples of the Goldie rank polynomials. -/
structure Goldie (M : Graph r χ ρ I) (σ : Representation ℂ G W) (L : Type) where
  proj : ρ.IntertwiningMap σ
  rank : Basis L ℂ W
  cell : I → L
  onto : Function.Surjective cell
  desc : L → Set J
  constant (i : I) : M.descent i = desc (cell i)
  a : I → ℂ
  nz (i : I) : a i ≠ 0
  image (i : I) : proj (M.b i) = a i • rank (cell i)

namespace Goldie
variable [Finite I] (P : Goldie M σ L)

theorem coord (l : L) (j : J) (h : j ∉ P.desc l) (i : I) :
    P.rank.coord l (P.proj (ρ (r j) (M.b i))) = P.rank.coord l (P.proj (M.b i)) := by
  let := Fintype.ofFinite I
  let x := ρ (r j) (M.b i)
  change P.rank.coord l (P.proj x) = _
  conv_rhs => rw [← M.b.sum_repr (M.b i)]
  rw [← M.b.sum_repr x,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_smul,map_smul,map_smul,map_smul]
  by_cases he : P.cell k = l
  · have hn : j ∉ M.descent k := by rwa [P.constant,he]
    rw [show M.b.repr x k = M.b.repr (M.b i) k from M.coord k j hn (M.b i)]
  · simp [P.image,he]

def graph : Graph r χ σ L where
  b := P.rank
  descent := P.desc
  sign := M.sign
  neg l j hj := by
    obtain ⟨i,rfl⟩ := P.onto l
    have h := congrArg P.proj (M.neg i j (by rwa [P.constant]))
    rw [IntertwiningMap.isIntertwining _ _ P.proj,map_neg,P.image,map_smul,← smul_neg] at h
    exact smul_right_injective W (P.nz i) h
  coord l j hj := by
    have he : (P.rank.coord l).comp (σ (r j)) = P.rank.coord l := by
      apply P.rank.ext
      intro m
      obtain ⟨i,rfl⟩ := P.onto m
      have h := P.coord l j hj i
      rw [IntertwiningMap.isIntertwining _ _ P.proj,P.image,map_smul,map_smul,map_smul] at h
      exact smul_right_injective ℂ (P.nz i) h
    exact fun y ↦ LinearMap.congr_fun he y

include P in
theorem lem_3_36 [Finite G] [Fintype L] :
    tau r χ σ = Set.range M.descent := by
  rw [P.graph.tau_eq]
  change Set.range P.desc = _
  exact Set.ext fun _ ↦ ⟨by
    rintro ⟨l,rfl⟩
    obtain ⟨i,rfl⟩ := P.onto l
    exact ⟨i,P.constant i⟩,by
    rintro ⟨i,rfl⟩
    exact ⟨P.cell i,(P.constant i).symm⟩⟩

end Goldie

end BMSZ.Counting.Continuation
