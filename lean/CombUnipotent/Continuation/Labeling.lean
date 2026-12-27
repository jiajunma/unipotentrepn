import CombUnipotent.Continuation.OrientTrace
import CombUnipotent.Continuation.ActualGroups

/-! # A proved catalogue for the actual inclusion at the neutral element -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

variable {xs : DualPart} {s : Kind} {G H L : Type} [Group G] [Group H]
  [Finite G] [Finite H] [Fintype L] {φ : H →* G}
variable {p q : Pair} {a b i : Branch}

theorem rank_of_tag {c : Component} (hp : Ranked c p)
    (he : tag c.b.full a p = tag c.b.full b q) : Ranked c q := by
  have hh := forget_tag (c := c) he
  unfold SameLabel at hh
  split at hh
  · exact hh ▸ hp
  rw [same_unordered] at hh
  rcases hh with rfl | rfl
  · exact hp
  · exact (Nat.add_comm _ _).trans hp

theorem even_good_spectrum (h : DualOrbit xs (root s))
    (hf : (Gpart xs s).b.full = false) :
    IsSpectrum 0 (Gpart xs s).x (diagram (good xs s) h.good.sorted) := by
  have hh := good_spectrum h.good
  have hz : extra (root s) = 0 := by
    change fullGroup (root s) = false at hf
    cases s <;> first | rfl | contradiction
  rw [hz] at hh
  exact hh

namespace Coordinates
variable (D : Coordinates φ xs s) (S : Resolution G L) (h : DualOrbit xs (root s))

omit [Finite H] in
theorem ranks {l : L} (he : D.code S i l = name xs s p q a b) :
    Ranked (Bpart xs s) p ∧ Ranked (Gpart xs s) q := by
  obtain ⟨p',q',hp,hq,a',b',ht,_⟩ := D.represents S i l
  have hn := Prod.mk.inj (ht.symm.trans he)
  exact ⟨rank_of_tag hp hn.1,rank_of_tag hq hn.2⟩

include h in
theorem traces {l : L} {X Y : Test} (he : D.code S i l = name xs s p q a b)
    (ht : Charts h i p q a b X Y) :
    (standard S φ l).SameTrace (X.prod Y) := by
  obtain ⟨hp,hq⟩ := D.ranks S he
  refine (D.sample_trace S i l hp hq he).trans (Test.SameTrace.prod ?_ ?_)
  · exact sample_frame hp _ (fun _ ↦ bad_spectrum (fun x hx ↦ (h.gl x hx).1)
      (Bad.valid_gl h)) (fun _ h' ↦ change_sign h') ht.1
  · exact sample_frame hq _ (even_good_spectrum h) (fun n hn ↦ by
      change n = 0 at hn
      rw [hn,pow_zero]
      rfl) ht.2

/-- Character comparison, embeddings and both directions of the label
classification are consequences of the coordinate square. -/
def catalogue (i : Branch) : Catalogue S φ h i where
  code := D.code S i
  inj := D.inj S i
  fromLabel l := by
    obtain ⟨p,q,hp,hq,a,b,he,_⟩ := D.represents S i l
    exact ⟨p,q,a,b,hp,hq,he⟩
  toLabel _ _ a b hp hq := D.onto S i hp hq a b
  embeds l _ _ _ _ hp hq he := D.embeds S i l hp hq he
  trace _ _ _ _ _ _ _ he ht := D.traces S h he ht

end Coordinates

/-- Specialization to the subgroups computed inside the signed permutations. -/
def actualCatalogue (h : DualOrbit xs (root s)) (i : Branch) (S : Resolution (integral xs s) L) :
    Catalogue S (wallIn xs s) h i := (actual xs s).catalogue S h i

end BMSZ.Counting.Continuation
