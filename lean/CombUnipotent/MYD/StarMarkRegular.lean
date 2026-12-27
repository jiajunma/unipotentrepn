import CombUnipotent.MYD.StarMarkAll

/-! # Positive regular defect in Proposition 9.4 -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS

/-- An infinite regular family. Here the printed map loses the entire
nonempty descent fibre, even though the source and target sizes agree. -/
theorem cStar_regular_failure {k : ℕ} (hk : 0 < k) :
    let xs : DualPart := [2*k,2*k]
    let z := eqPair (2*k)
    let E : ILS := [intPair z]
    let F : ILS := [(0,0),intPair (eqPair k)]
    Partition (orthogonal .Cstar) xs ∧ DualPart.RegularDescent xs (z.1+z.2) ∧
    (z.1+z.2)-xs.tail.sum = 2*k ∧
    generator E ∈ markedFibre .Dstar (DualPart.momentDescent xs (z.1+z.2)) z ∧
    generator F ∈ markedFibre .Cstar xs z ∧ Descends F.unmark E.unmark ∧
    cStarWith z k k (generator E) = 0 ∧ cStar z k (generator E) F.marked = 1 := by
  intro xs z E F
  have he : Typed .Dstar E := ⟨(allowed_int .Dstar z).mpr rfl,trivial⟩
  have hf : Typed .Cstar F :=
    ⟨allowed_zero _,(allowed_int .Dstar (eqPair k)).mpr rfl,trivial⟩
  have hem : ILS.unmark [] = [] := rfl
  have hE : E.unmark = [z] := by simp [E,hem]
  have hF : F.unmark = [(0,0),eqPair k] := by simp [F,hem,absPair,intPair,eqPair]
  have hz : z.1 + z.2 = xs.sum := by simp [xs,z,eqPair]
  have hd : z.1+z.2-xs.tail.sum = 2*k := by simp [xs,z,eqPair]
  have hr : DualPart.RegularDescent xs (z.1+z.2) :=
    Or.inr ⟨by simp [xs,z,eqPair,hk],rfl⟩
  have hc : cols F.unmark = xs := by rw [hF]; simp [cols,rows,xs,eqPair,two_mul]
  have hp : Partition (orthogonal .Cstar) xs := hc ▸ hf.signed.partition
  have hs : HasShape E.unmark (DualPart.addFirst (2*k) xs.tail) := by
    intro i
    rw [hE]; simp [cols,rows,z,eqPair,xs]
  have ht : HasShape F.unmark xs := fun _ ↦ by rw [hc]
  have se : sig E.unmark = z := by rw [hE]; simp [sig,fc]
  have sf : sig F.unmark = z := by rw [hF]; simp [sig,fc,z,eqPair,two_mul]
  have hx : Descends F.unmark E.unmark := by
    apply CutTail.descends (a := eqPair k)
    rw [hE,hF]
    refine ⟨⟨by dsimp [z,eqPair]; omega,by dsimp [z,eqPair]; omega⟩,?_⟩
    rw [remove,hd_cons,show z - eqPair k = eqPair k by
      simp only [z,eqPair,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub]; omega]
    rfl
  refine ⟨hp,hr,hd,⟨E,he,by rwa [DualPart.momentDescent,hd],se,rfl⟩,
    ⟨F,hf,ht,sf,rfl⟩,hx,?_,?_⟩
  · rw [cStarWith_generator,cStarTerm,bdWeight_printed_regular hp.sorted hs hz rfl hk,
      LinearMap.zero_apply]
  · rw [← sf,cStar_coeff hp.sorted he hf hs ht,ite_eq_left hx]

end BMSZ.Orbit.MYD.Theta
