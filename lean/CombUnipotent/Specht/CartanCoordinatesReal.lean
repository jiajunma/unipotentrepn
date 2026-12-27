import CombUnipotent.Specht.CartanCoordinates
import CombUnipotent.CountingProof.CartanPair

/-!
# The real involution and the three sorts of coordinates

The involution exchanges the members of each complex pair and reverses
both weights, reverses the compact weights and fixes the split weights.
On the compact part we retain the signs of the definite planes.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv Finset SignedPerm Paired Roots Sum
open scoped Classical

variable {I J K : Type} {t s r : ℕ}

private theorem split_blocks (g : SignedPerm (I ⊕ J))
    (h : ∀ x, (g.π x).isRight = x.isRight) :
    ∃ a b, blocks (a,b) = g := by
  obtain ⟨⟨a,b⟩,he⟩ := (block_range (Equiv.refl _) g).mpr h
  exact ⟨a,b,he⟩

private theorem commute_blocks (a c : SignedPerm I) (b d : SignedPerm J) :
    Commute (blocks (a,b)) (blocks (c,d)) ↔ Commute a c ∧ Commute b d := by
  simp only [Commute,SemiconjBy,← map_mul,blocks_injective.eq_iff,Prod.mk_mul_mk,Prod.mk.injEq]

/-- Sign reversal on a compact coordinate. -/
def compact (I : Type) : SignedPerm I := ⟨1,fun _ ↦ -1,by simp⟩

/-- Reversal followed by exchange gives the sum root on a complex pair. -/
def complexPair (I : Type) : SignedPerm (Doubled I) :=
  ⟨Paired.swap I,fun _ ↦ -1,by simp⟩

theorem commute_pair (g : SignedPerm (Doubled I)) : Commute g (complexPair I) ↔ g ∈ H I := by
  constructor
  · intro h
    have hp : PairedLines g.π :=
      fun x ↦ congrArg (fun u : SignedPerm (Doubled I) ↦ u.π x) h.eq
    refine ⟨base hp,?_⟩
    rintro ⟨i,_|_⟩
    · rfl
    have he := congrArg (fun u : SignedPerm (Doubled I) ↦ u.ε (i,false)) h.eq
    simpa [complexPair] using he
  · intro h
    obtain ⟨⟨q,hq⟩,he⟩ := mem_H.mp h
    have ha (i : I) : g.π (i,true) = Paired.swap I (g.π (i,false)) :=
      Prod.ext ((hq (i,true)).trans (hq (i,false)).symm) (other_bit ⟨g,h⟩ i)
    apply SignedPerm.ext
    · apply Equiv.ext
      rintro ⟨i,_|_⟩
      · exact ha i
      change g.π (i,false) = Paired.swap I (g.π (i,true))
      rw [ha]
      exact (congrArg (fun p : Perm _ ↦ p (g.π (i,false))) (swap_sq I)).symm
    · funext x
      rcases x with ⟨i,_|_⟩ <;> simp [complexPair,he (i,true)]

private theorem commute_compact (g : SignedPerm I) : Commute g (compact I) := by
  refine SignedPerm.ext (by simp [compact]) ?_
  funext i
  simp [compact]

theorem commute_compact_split (g : SignedPerm (I ⊕ J)) :
    Commute g (blocks (compact I,1)) ↔ ∃ a b, blocks (a,b) = g := by
  constructor
  · intro h
    apply split_blocks
    intro x
    have he := congrArg (fun u : SignedPerm (I ⊕ J) ↦ u.ε x) h.eq
    have hp : (blocks (compact I,(1 : SignedPerm J))).π x = x := by
      cases x <;> rfl
    simp only [mul_sign,hp] at he
    rcases g.signs x with hε|hε <;> cases hy : g.π x <;> cases x <;>
      first | rfl | norm_num [hε,hy,compact] at he
  · rintro ⟨a,b,rfl⟩
    exact (commute_blocks ..).mpr ⟨commute_compact a,Commute.one_right b⟩

abbrev Axes (t s r : ℕ) (K : Type) := Doubled (Fin t) ⊕ ((Fin s ⊕ Fin r) ⊕ K)

/-- Real conjugation on the index set of weights. -/
def realAction (t s r : ℕ) (K : Type) : SignedPerm (Axes t s r K) :=
  blocks (complexPair _,blocks (compact _,1))

/-- Only the compact positive planes are marked. -/
def positive : Axes t s r K → Bool
  | .inr (.inl i) => i.isRight
  | _ => false

private theorem blocks_of_commute {g : SignedPerm (Axes t s r K)}
    (hc : Commute g (realAction t s r K)) :
    ∃ (a : SignedPerm (Doubled (Fin t))) (b : SignedPerm ((Fin s ⊕ Fin r) ⊕ K)),
      blocks (a,b) = g := by
  have hf (x : Axes t s r K) : (realAction t s r K).π x = x ↔ x.isRight = true := by
    rcases x with ⟨i,_|_⟩ | ((u|v)|k) <;> simp [realAction,complexPair,compact]
  apply split_blocks
  intro x
  have he := congrArg (fun u : SignedPerm (Axes t s r K) ↦ u.π x) hc.eq
  have hp : g.π ((realAction t s r K).π x) = (realAction t s r K).π (g.π x) := he
  apply Bool.eq_iff_iff.mpr
  rw [← hf,← hf,← hp,g.π.injective.eq_iff]

theorem normalMap_injective : Function.Injective (normalMap t s r K) := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  change blocks (a.val,blocks (blocks b,c)) = blocks (a'.val,blocks (blocks b',c')) at h
  simp only [blocks_injective.eq_iff,Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) (Prod.ext h.2.1 h.2.2)

/-- The first centralizer fixes the three summands, the compact signs split the
middle summand, and the paired centralizer gives H. -/
theorem normalMap_iff (g : SignedPerm (Axes t s r K)) :
    (Commute g (realAction t s r K) ∧ ∀ x, positive (g.π x) = positive x) ↔
      ∃ u, normalMap t s r K u = g := by
  constructor
  · rintro ⟨hc,hp⟩
    obtain ⟨a,b,rfl⟩ := blocks_of_commute hc
    rw [realAction,commute_blocks,commute_pair,commute_compact_split] at hc
    obtain ⟨ha,f,y,rfl⟩ := hc
    obtain ⟨u,v,rfl⟩ := split_blocks f (fun i ↦ hp (.inr (.inl i)))
    exact ⟨(⟨a,ha⟩,(u,v),y),rfl⟩
  · rintro ⟨⟨a,⟨u,v⟩,y⟩,rfl⟩
    refine ⟨?_,?_⟩
    · change Commute (blocks (a.val,blocks (blocks (u,v),y))) _
      rw [realAction,commute_blocks,commute_pair,commute_compact_split]
      exact ⟨a.prop,blocks (u,v),y,rfl⟩
    · rintro (x|((i|j)|k)) <;> rfl

/-- The finite coordinate conditions for a real permutation. -/
def RealLines (p : Perm (Doubled (Axes t s r K))) : Prop :=
  Commute p (onLines (realAction t s r K)) ∧ ∀ x, positive (p x).1 = positive x.1

theorem realLines_iff (g : SignedPerm (Axes t s r K)) :
    RealLines (onLines g) ↔ ∃ u, normalMap t s r K u = g := by
  rw [← normalMap_iff]
  have he : Commute (onLines g) (onLines (realAction t s r K)) ↔
      Commute g (realAction t s r K) := by
    simp only [Commute,SemiconjBy,← map_mul,onLines_injective.eq_iff]
  exact and_congr he ⟨fun h x ↦ h (x,false),fun h x ↦ h x.1⟩

/-- The full centralizer on the doubled coordinate set, before determinant one. -/
theorem normalizer_iff (p : Perm (Doubled (Axes t s r K))) :
    PairedLines p ∧ RealLines p ↔ ∃! x, onLines (normalMap t s r K x) = p := by
  constructor
  · rintro ⟨hp,hr⟩
    obtain ⟨g,rfl,_⟩ := (paired_iff p).mp hp
    obtain ⟨u,rfl⟩ := (realLines_iff _).mp hr
    exact ⟨u,rfl,fun y hy ↦ normalMap_injective (onLines_injective hy)⟩
  · rintro ⟨x,rfl,_⟩
    exact ⟨onLines_paired _,(realLines_iff _).mpr ⟨x,rfl⟩⟩

/-- A unique real Weyl element acts on the indicated lines. -/
theorem realWeyl_iff [DecidableEq K] [Fintype K] (p : Perm (Doubled (Axes t s r K)))
    (z : Doubled (Axes t s r K) → ℂ) :
    ((matrix p z * gram _ * (matrix p z).transpose = gram _ ∧ (matrix p z).det = 1) ∧
      RealLines p) ↔
    Reciprocal z ∧ ∃! x : realWeyl t s r K, onLines (normalMap t s r K x.val) = p := by
  rw [gram_iff]
  constructor
  · rintro ⟨⟨⟨hp,hz⟩,hd⟩,hr⟩
    obtain ⟨u,rfl,_⟩ := (normalizer_iff p).mp ⟨hp,hr⟩
    rw [determinant _ hz] at hd
    exact ⟨hz,⟨u,hd⟩,rfl,fun y hy ↦ Subtype.ext (normalMap_injective (onLines_injective hy))⟩
  · rintro ⟨hz,u,rfl,_⟩
    exact ⟨⟨⟨onLines_paired _,hz⟩,(determinant _ hz).trans u.prop⟩,
      (realLines_iff _).mpr ⟨_,rfl⟩⟩

variable {c d : ℕ}

/-- The d-coloured subset of the split coordinates. -/
def selected : Axes t s r (Fin c ⊕ Fin d) → Bool
  | .inr (.inr i) => i.isRight
  | _ => false

theorem selected_iff (x : Normalizer t s r (Fin c ⊕ Fin d)) :
    (∀ i, selected (onLines (normalMap t s r _ x) i).1 = selected i.1) ↔
      cross x.2.2 (splitChar c d) = splitChar c d := by
  rw [splitChar,cross_signChar,signChar_bijective.1.eq_iff,funext_iff]
  refine Iff.trans ?_ (fixes_symm ..).symm
  constructor
  · intro h i
    exact h (.inr (.inr i),false)
  · rintro h ⟨i|(j|k),b⟩
    · rfl
    · rfl
    · exact h k

/-- The character stabilizer on all three types of coordinates, without imposing
a separate parity condition on either of the two split blocks. -/
theorem stabilizer_coordinates (p : Perm (Doubled (Axes t s r (Fin c ⊕ Fin d))))
    (z : Doubled (Axes t s r (Fin c ⊕ Fin d)) → ℂ) :
    (((matrix p z * gram _ * (matrix p z).transpose = gram _ ∧ (matrix p z).det = 1) ∧
      RealLines p) ∧ ∀ i, selected (p i).1 = selected i.1) ↔
    Reciprocal z ∧ ∃! x : stabilizer t s r c d, onLines (embed false t s r c d x.val) = p := by
  rw [realWeyl_iff]
  constructor
  · rintro ⟨⟨hz,x,rfl,_⟩,hs⟩
    obtain ⟨y,hy⟩ := (stabilizer_iff t s r c d x.val).mpr ⟨x.prop,(selected_iff x.val).mp hs⟩
    rw [← hy]
    refine ⟨hz,y,rfl,fun v hv ↦ Subtype.ext (merge_injective t s r c d ?_)⟩
    exact normalMap_injective (onLines_injective hv)
  · rintro ⟨hz,x,rfl,_⟩
    let y := merge t s r c d x.val
    have hy := (stabilizer_iff t s r c d y).mp ⟨x,rfl⟩
    exact ⟨⟨hz,⟨y,hy.1⟩,rfl,fun v hv ↦ Subtype.ext (normalMap_injective (onLines_injective hv))⟩,
      (selected_iff y).mpr hy.2⟩

end BMSZ.Counting.Wreath.TypeD.Lines
