import CombUnipotent.MYD.MixedACCollision
import CombUnipotent.MYD.TypedTwist
import CombUnipotent.CountingProof.Levi

/-!
# A sharp mixed criterion for compact residual orthogonal groups

A pair of bad rows of length k acts on a compact residual packet of
dimension n. Twisting by the two component characters supplies all four
inputs. The weak cycle is a single signed orbit. Its two odd lengths see
independent characters exactly when k < n.
-/

noncomputable section

namespace BMSZ.Construction.MixedAC
open DualPart Orbit Counting Orbit.SYD
open Analysis (Kind)

/-- A necessary test for any equivariant cycle map. -/
theorem stabilizer_necessary {P A H : Type*} (ac : P → A)
    (tw : H → P → P) (act : H → A → A)
    (ht : ∀ h p, ac (tw h p) = act h (ac p)) (hi : Function.Injective ac) :
    ∀ p h, act h (ac p) = ac p → tw h p = p :=
  fun p h he ↦ hi ((ht h p).trans he)

/-- This test suffices whenever every fibre of the weak invariant is
contained in one orbit of twists. For a one-dimensional bundle one can
test its stabilizer by restricting the twist to the orbit stabilizer. -/
theorem stabilizer_iff {P A W H : Type*} (ac : P → A) (forget : A → W)
    (tw : H → P → P) (act : H → A → A)
    (ht : ∀ h p, ac (tw h p) = act h (ac p))
    (htrans : ∀ p q, forget (ac p) = forget (ac q) → ∃ h, tw h p = q) :
    Function.Injective ac ↔ ∀ p h, act h (ac p) = ac p → tw h p = p := by
  refine ⟨stabilizer_necessary ac tw act ht,?_⟩
  intro h p q he
  obtain ⟨a,rfl⟩ := htrans p q (congrArg forget he)
  exact (h p a ((ht a p).symm.trans he.symm)).symm

namespace Compact

variable {n k : ℕ} {s : Kind}

def target (n k : ℕ) : SYD :=
  [(n-k,0),eqPair ((k-n)/2),(min n k,0)]

/-- The coefficients and all three rows in Construction (9.36). -/
theorem weak_image (hs : s = .B ∨ s = .D) (h : k%2 = n%2) :
    inductionMap s k (basis [(n,0)]) = basis (target n k) := by
  have ho : oddFree s = true := by rcases hs with rfl|rfl <;> rfl
  have he : orthogonal s = true := by rcases hs with rfl|rfl <;> rfl
  have hr : rows [(n,0)] = n := by simp [rows]
  have hm : (k-n)%2 = 0 := by omega
  have hc : choices s k [(n,0)] =
      {if n ≤ k then eqPair ((k-n)/2) else (n-k,0)} := by
    simp only [choices,hr,ho,↓reduceIte]
    split
    · rfl
    ext ⟨a,b⟩
    rw [mem_splits,Finset.mem_singleton,Prod.mk.injEq,hd_cons]
    constructor
    · rintro ⟨ha,⟨_,hb⟩,_⟩
      exact ⟨by omega,by omega⟩
    · rintro ⟨rfl,rfl⟩
      refine ⟨by omega,⟨by omega,by omega⟩,?_⟩
      rcases hs with rfl|rfl <;> simp [quaternionic]
  have ht : term s k [(n,0)] (if n ≤ k then eqPair ((k-n)/2) else (n-k,0)) =
      target n k := by
    simp only [term,changeRows,hr,ho,↓reduceIte,Change.apply,target]
    split <;> simp [eqPair,Prod.ext_iff,hm] <;> omega
  rw [inductionMap_basis,induced,hc,Finset.sum_singleton,ht,hr]
  simp [SYD.multiplicity,he,hm,basis]

/-- Coordinates are the positive and negative component characters.
On the general linear factor both restrict to the sign character. -/
def levi (u : Bool × Bool) : Bool × Bool := (xor u.1 u.2,u.1)

theorem levi_bijective : Function.Bijective levi := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rintro ⟨a,b⟩
    exact ⟨(b,xor a b),by cases a <;> cases b <;> rfl⟩

def sign (u : Bool) : ℤ := if u then -1 else 1

/-- The two odd lengths record disconnected characters. The even length
retains its multiplicities, with no dependence on either twist. -/
def marked (k n : ℕ) (u : Bool × Bool) : ILS :=
  [(sign u.1 * ↑(n-k),0),(↑((k-n)/2),↑((k-n)/2)),(sign u.2 * ↑(min n k),0)]

theorem unmark (k n : ℕ) (u : Bool × Bool) : (marked k n u).unmark = target n k := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> simp [marked,sign,ILS.unmark,target,eqPair] <;> omega

theorem twist (k n : ℕ) (u : Bool × Bool) :
    (marked k n (false,false)).twistBD (sign u.1) (sign u.2) = marked k n u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [marked,sign,ILS.twistBD,List.mapIdx_cons,ILS.twistBDRow]

def orbit (n k : ℕ) (u : Bool × Bool) : ILS.MarkedCycle :=
  ACResult.linearTwist (sign u.1) (sign u.2) (MYD.generator (marked k n (false,false)))

theorem orbit_eq (n k : ℕ) (u : Bool × Bool) :
    orbit n k u = MYD.generator (marked k n u) := by
  rw [orbit,MYD.twist_generator,twist]

theorem orbit_injective_iff (hk : 0 < k) :
    Function.Injective (orbit n k) ↔ k < n := by
  have hh (x y : Bool × Bool) (he : orbit n k x = orbit n k y) :
      marked k n x = marked k n y := by
    rw [orbit_eq,orbit_eq] at he
    apply ACResult.singleton_eq (by simp [marked])
    simpa [ACResult.realize,MYD.generator] using he
  constructor
  · intro hi
    by_contra! hn
    have he : orbit n k (false,false) = orbit n k (true,false) := by
      rw [orbit_eq,orbit_eq]
      simp [marked,Nat.sub_eq_zero_of_le hn]
    exact Bool.false_ne_true (congrArg Prod.fst (hi he))
  · rintro hn ⟨a,b⟩ ⟨c,d⟩ he
    have hx := hh _ _ he
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [marked,sign] at hx ⊢ <;> omega

/-- The sorted dual input before removal of the bad pair. -/
def dual (s : Kind) (n k : ℕ) : DualPart :=
  (if n ≤ k then [k,k,n-1] else [n-1,k,k]) ++ (if s = .D then [1] else [])

theorem dual_spec (hs : s = .B ∨ s = .D) (hn : 4 ≤ n) (hk : 0 < k)
    (hp : n%2 = badParity (root s)) (he : k%2 = n%2) :
    DualOrbit (dual s n k) (root s) ∧
    good (dual s n k) s = (n-1) :: (if s = .D then [1] else []) ∧
    bad (dual s n k) s = [k] := by
  have hp' : (n-1)%2 = 1 - n%2 := by omega
  rcases hs with rfl|rfl <;> simp [root,badParity,oddRows] at hp
  all_goals
    unfold dual
    split <;> refine ⟨⟨List.Pairwise.sortedGE ?_,?_,?_,?_⟩,?_⟩
  all_goals
    simp [root,badParity,oddRows,List.count_cons,good,bad,goodRows,glColumns,parityRows,
      halfOther,hp',he,hp,halfPairs]
  all_goals first | omega | (intro a ha; split_ifs <;> omega)

theorem dual_no_four (hs : s = .B ∨ s = .D) (hn : 4 ≤ n) (hk : 0 < k)
    (hp : n%2 = badParity (root s)) (he : k%2 = n%2) : NoFour (dual s n k) := by
  have h := (dual_spec hs hn hk hp he).1
  intro i hi
  rw [row,row,regular_eq h.sorted h.positive]
  by_cases hsmall : i ≤ 4
  · interval_cases i <;> rcases hs with rfl|rfl <;> unfold dual <;> split <;> simp <;> omega
  · have hl : (dual s n k).length ≤ i-1 := by
      rcases hs with rfl|rfl <;> unfold dual <;> split <;> simp <;> omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hl]

theorem shape (hs : s = .B ∨ s = .D) (hn : 4 ≤ n) (hk : 0 < k)
    (hp : n%2 = badParity (root s)) (he : k%2 = n%2) :
    goodBV (dual s n k) s = [n] ∧
    HasShape (target n k) (bvFull (dual s n k) (root s)) ∧
    sig (target n k) = (n+k,k) := by
  obtain ⟨h,hg,hb⟩ := dual_spec hs hn hk hp he
  have hc : goodBV (dual s n k) s = [n] := by
    rw [goodBV,hg]
    rcases hs with rfl|rfl <;> simp [root,bvCols,bvPairs] <;> omega
  have hm : (k-n)%2 = 0 := by omega
  refine ⟨hc,?_,by simp [target,sig,fc,eqPair]; omega⟩
  intro i
  rw [h.bv_columns]
  change _ = (glRaw (goodBV _ _) (bad _ _)).getD i 0
  rw [hc,hb]
  suffices glRaw [n] [k] = cols (target n k) by rw [this]
  apply List.Perm.eq_of_pairwise' (glRaw_sorted _ _).pairwise (sorted _).pairwise
  apply (glRaw_perm _ _).trans
  rcases le_total n k with hnk|hkn
  · have ht : cols (target n k) = [k,k,n] := by simp [target,cols,rows,eqPair]; omega
    rw [ht]
    exact show ([n] ++ [k,k]).Perm ([k,k] ++ [n]) from List.perm_append_comm
  · have ht : cols (target n k) = [n,k,k] := by simp [target,cols,rows,eqPair]; omega
    rw [ht]; exact List.Perm.refl _

/-- The packet transfer requires only twisting a single initial line.
Its character on the connected factors is the same throughout this orbit. -/
theorem packet_iff {P A : Type*} (hk : 0 < k) (f : Bool × Bool → P)
    (hf : Function.Bijective f) (ac : P → A) (line : ILS.MarkedCycle → A)
    (hl : Set.InjOn line (Set.range (orbit n k)))
    (ht : ∀ u, ac (f (levi u)) = line (orbit n k u)) :
    Function.Injective ac ↔ k < n := by
  rw [← orbit_injective_iff hk]
  constructor
  · intro hi a b he
    apply levi_bijective.injective
    apply hf.injective
    apply hi
    rw [ht,ht,he]
  · intro hi x y he
    obtain ⟨a,rfl⟩ := hf.surjective x
    obtain ⟨b,rfl⟩ := hf.surjective y
    obtain ⟨u,rfl⟩ := levi_bijective.surjective a
    obtain ⟨v,rfl⟩ := levi_bijective.surjective b
    rw [ht,ht] at he
    exact congrArg (f ∘ levi) (hi (hl ⟨_,rfl⟩ ⟨_,rfl⟩ he))

end Compact
end BMSZ.Construction.MixedAC
