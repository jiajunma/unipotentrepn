import CombUnipotent.Symmetric.MarkedCrossOrbits

/-! # Induction from the cross stabilizers and independence of representatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open MulAction Representation JInduction Finset
open scoped Classical

variable {n : ℕ} (u : Bool)

theorem imSign_congr {x y : Marked n} (h : x = y) (k : x.stab) (l : y.stab) (he : k.val = l.val) :
    x.imSign u k = y.imSign u l := by
  subst y
  rw [show k = l from Subtype.ext he]

theorem summand_move {x y : Marked n} {g : S n} (h : y = g • x) :
    (summand u x).character = (summand u y).character := by
  unfold summand
  refine CrossAction.transport _ _ _ _ (stabilizerEquivStabilizer h).toEquiv g ?_ ?_
  · intro k
    change (stabilizerEquivStabilizer h k).val * g = g * k.val
    rw [stabilizerEquivStabilizer_apply, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
  · intro k
    rw [Wreath.line_char, Wreath.line_char]
    exact sign_transport h k u

theorem induced_eq_summand {H : Subgroup (S n)} (χ : H →* ℂ) (x : Marked n) (h : H = x.stab)
    (hs : ∀ k, χ k = x.imSign u (MulEquiv.subgroupCongr h k)) :
    (ind H.subtype (characterLine χ)).character = (summand u x).character := by
  subst H
  have he : χ = x.imSign u := MonoidHom.ext fun k ↦ hs k
  rw [he, summand]

variable {U : Marked n → Prop} (K : Classes U → Subgroup (S n)) (χ : ∀ c, K c →* ℂ)

def inducedSum :=
  directSum (fun c : Classes U ↦ ind (K c).subtype (characterLine (χ c)))

theorem inducedSum_standard {a : Classes U → Marked n} (ha : Represents U a)
    (hk : ∀ c, K c = (a c).stab)
    (hs : ∀ c k, χ c k = (a c).imSign u (MulEquiv.subgroupCongr (hk c) k)) :
    (table U u).Standard (inducedSum K χ) := by
  let : Fintype (Classes U) := (table U u).index
  intro g
  rw [inducedSum, char_sum]
  refine sum_congr rfl ?_
  intro c _
  obtain ⟨b, hb⟩ := ha.move c
  exact congrFun ((induced_eq_summand u (χ c) (a c) (hk c) (hs c)).trans
    (summand_move u hb.symm)) g

theorem inducedSum_iso {a : Classes U → Marked n} (ha : Represents U a)
    (hk : ∀ c, K c = (a c).stab)
    (hs : ∀ c k, χ c k = (a c).imSign u (MulEquiv.subgroupCongr (hk c) k)) :
    Nonempty ((inducedSum K χ).Equiv (orbitRep U u)) := by
  apply CrossAction.char_iff.mp
  funext g
  exact (inducedSum_standard u K χ ha hk hs g).trans (orbitRep_standard U u g).symm

end BMSZ.Counting.Symmetric.Marked
