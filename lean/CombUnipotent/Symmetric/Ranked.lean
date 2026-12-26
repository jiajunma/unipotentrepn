import CombUnipotent.Symmetric.Profile

/-! # Recover the three Cartan sizes from a nonzero pair of intermediate diagrams -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

abbrev Ranked (n : ℕ) := Σ x : Profile n, Nat.Partition (2*x.t) × Nat.Partition x.mid

def forget (k : Ranked n) : Matching.Pair :=
  (partitionDiagram k.2.1,partitionDiagram k.2.2)

theorem forget_injective : Function.Injective (forget (n := n)) := by
  rintro ⟨x,p,q⟩ ⟨y,r,s⟩ he
  change (partitionDiagram p,partitionDiagram q) = (partitionDiagram r,partitionDiagram s) at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have ht := congrArg YoungDiagram.card h₁
  have hc := congrArg YoungDiagram.card h₂
  rw [partitionDiagram_card,partitionDiagram_card] at ht hc
  have hxy : x = y := by
    unfold Profile.mid at hc
    cases x
    cases y
    simp only [Profile.mk.injEq]
    simp only at ht hc
    omega
  subst y
  rw [partitionDiagram_injective h₁,partitionDiagram_injective h₂]

theorem forget_sign (k : Ranked n) (h : P.card = n) :
    Matching.indexSig P (forget k) = k.1.signature := by
  have ht := k.1.total
  have hc := k.1.bound
  rw [Matching.indexSig,forget,Profile.signature]
  simp only [partitionDiagram_card,Profile.mid,Profile.d,h,Prod.mk.injEq]
  unfold Profile.mid at *
  omega

theorem strip_le {unitary : Bool} (h : strip unitary P Q ≠ 0) : P.card ≤ Q.card := by
  rw [Source.strip_iff] at h
  split at h
  · exact fits_le (by assumption)
  · contradiction

theorem supported {unitary : Bool} {T : Matching.Pair} (hp : P.card = n)
    (hw : weight unitary P T ≠ 0) : T ∈ Set.range (forget (n := n)) := by
  rw [factor] at hw
  obtain ⟨he,h₂⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨hc,h₁⟩ := mul_ne_zero_iff.mp he
  have h₁ := strip_le h₁
  have h₂ := strip_le h₂
  have h : T.1.card = 2 * (T.1.card/2) := by
    unfold Matching.coreDim at hc
    split at hc
    · assumption
    · contradiction
  let x : Profile n := ⟨T.1.card/2,T.2.card-T.1.card,by omega⟩
  have hg : T.1.card = 2*x.t := h
  have hf : T.2.card = x.mid := by simp only [Profile.mid,x]; omega
  obtain ⟨p,hp⟩ := Pieri.partition_of_card hg
  obtain ⟨q,hq⟩ := Pieri.partition_of_card hf
  exact ⟨⟨x,p,q⟩,Prod.ext hp hq⟩

end BMSZ.Counting.Symmetric
