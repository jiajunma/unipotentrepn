import CombUnipotent.Continuation.Conjugate
import CombUnipotent.Continuation.Restriction

/-! # Character transport between the two diagonal orientations -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal

variable {n : ℕ} (P : Nat.Partition n)

theorem chosen_odd (hn : n ≠ 0) (a : Branch) {t : SignedPerm (Letters n)}
    (ht : parity t = -1) (g : even (Letters n)) :
    (chosen P a).character (carry t g) = (chosen P (turn true a)).character g := by
  let F (z : ℂ) (k : even (Letters n)) := (piece (youngMetric P) z).character k
  change F (eigen n a) (carry t g) = F (eigen n (turn true a)) g
  rw [eigen_turn n hn]
  rcases eigen_cases n a with he|he
  · rw [he]
    exact switched_plus _ ht _
  · rw [he,neg_neg]
    exact switched_minus _ ht _

theorem chosen_transport (hn : n ≠ 0) (a : Branch) (u : Bool)
    {t : SignedPerm (Letters n)} (ht : parity t = if u then -1 else 1)
    {g h : even (Letters n)} (he : h.val = t * g.val * t⁻¹) :
    (chosen P (turn u a)).character g = (chosen P a).character h := by
  cases u with
  | true =>
    have ho : parity t⁻¹ = -1 := (Wreath.parity_inv t).trans ht
    have hc : h = carry t⁻¹ g := Subtype.ext (by simpa only [carry,inv_inv] using he)
    rw [hc,chosen_odd P hn _ ho]
  | false =>
    let b : even (Letters n) := ⟨t,mem_even.mpr ht⟩
    have hc : h = b * g * b⁻¹ := Subtype.ext he
    rw [hc,char_conj]
    rfl

theorem change_sign {xs : DualPart} {s : Kind} {i : Branch} {r : ℕ}
    (h : Counting.branch (nb xs s) r = i) :
    (-1 : ℂ) ^ r = if changed xs s i then -1 else 1 := by
  subst i
  simp only [neg_one_pow_eq_ite,Nat.even_iff,changed,Counting.branch]
  split_ifs <;> first | rfl | contradiction | omega

theorem sample_half {c : Component} {p : Pair} {μ : YoungDiagram}
    (hp : Ranked c p) (hs : Split c p) (a : Branch) (u : Bool)
    (hc : IsSpectrum 0 c.x μ)
    {x : Letters p.1.card → ℤ} (hx : ∀ j, x j ≠ 0) (ht : IsSpectrum 0 x μ)
    (ho : (-1 : ℂ) ^ negatives x = if u then -1 else 1) :
    (sample hp u a).SameTrace (halfTest p.1 hx a) := by
  let d := doubleChart hp hs
  obtain ⟨hy,k,hk,hk'⟩ := signed_transport d hc ht c.nonnegative hx
  refine ⟨(toStabilizer d hy hk').toEquiv,fun g ↦ ?_⟩
  change (atomRep hp u a).character (put c g) =
    (chosen (part p.1) a).character (toEven hx (toStabilizer d hy hk' g))
  rw [atom_split hp hs]
  exact chosen_transport _ hs.2.2 a u (hk.trans ho) (toStabilizer_val d hy hk' g)

theorem sample_frame {c : Component} {p : Pair} {μ : YoungDiagram} {a : Branch}
    {ok : ℕ → Prop} {X : Test} (hp : Ranked c p) (u : Bool)
    (hc : c.b.full = false → IsSpectrum 0 c.x μ)
    (ho : ∀ n, ok n → (-1 : ℂ) ^ n = if u then -1 else 1)
    (h : Frame c μ ok p a X) : (sample hp u a).SameTrace X := by
  cases h with
  | ordinary hp' hn =>
    refine ⟨Equiv.refl _,fun g ↦ ?_⟩
    exact congrFun (atom_ordinary hp hn u a) (put c g)
  | diagonal hs x hx ht ha =>
    exact sample_half hp hs a u (hc hs.1) hx ht (ho _ ha)

end BMSZ.Counting.Continuation
