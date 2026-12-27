import CombUnipotent.Theory.TypeAPacketPlace

/-! # The deck action in the normalized unitary induction of Theorem 2.3 -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open Covariant.Signature InducedUnitary MeasureTheory

variable {G H L : Type} [Group G] [Group H] [Group L]
  {pq rs : Signs} {cv : Bool}

def signPoint : (c : Bool) → (s : Signs) → group (c,s)
  | false, _ => 1
  | true, s => centerSign s

theorem centerCommutes (e : G ≃* group (true,pq)) (g : G) :
    g * e.symm (centerSign pq) = e.symm (centerSign pq) * g := by
  apply e.injective
  rw [map_mul,map_mul,e.apply_symm_apply]
  apply Opposition.phase_injective
  · rw [map_mul,map_mul,projected,one_mul,mul_one]
  · rw [map_mul,map_mul,mul_comm]

theorem centerSquare (e : G ≃* group (true,pq)) :
    e.symm (centerSign pq) * e.symm (centerSign pq) = 1 := by
  apply e.injective
  rw [map_mul,e.apply_symm_apply,map_one]
  apply Opposition.phase_injective
  · rw [map_mul,projected,one_mul,map_one]
  · rw [map_mul,phase,map_one,neg_mul_neg,one_mul]

variable [TopologicalSpace G] {Q K : Subgroup G}
  [MeasurableSpace K] {dk : Measure K} {D : Decomposition Q dk}

theorem modulus (q : Q) (h : (q : G) * q = 1) : D.δ q = 1 := by
  have he : D.δ q * D.δ q = 1 := by
    rw [← map_mul,show q * q = 1 from Subtype.ext h,map_one]
  nlinarith [D.positive q]

theorem centralSection {X : Action H} {Z : Action G} (S : Sections D X Z) (q : Q)
    (hc : ∀ g : G, g * q = q * g) (h : (q : G) * q = 1)
    (hs : ∀ x, X.act (S.levi q) x = -x) (v : Z.V) :
    Z.act q v = -v := by
  apply S.faithful
  apply ContinuousMap.ext
  intro g
  rw [S.translate,hc,S.covariance,modulus q h,Real.sqrt_one,Complex.ofReal_one,
    one_smul,hs,map_neg]
  rfl

variable {X : Action L} {Y : Action H} {Z : Action G}
  (e : G ≃* group (cv,pq)) (f : H ≃* group (cv,rs))
  (S : Sections D (tensor X Y) Z)

/-- The element over the identity is in the parabolic. It has trivial
general linear coordinate and projects to the same sign on the residual group. -/
def LeviSign : Prop :=
  cv = true → ∃ q : Q, q.val = e.symm (signPoint cv pq) ∧
    S.levi q = (1,f.symm (signPoint cv rs))

theorem induced_genuine (h : LeviSign e f S) (hy : (unitary f).Genuine Y) :
    (unitary e).Genuine Z := by
  cases cv with
  | false => exact linear_genuine e _
  | true =>
    apply (cover_genuine e Z).mpr
    obtain ⟨q,hq,hl⟩ := h rfl
    change q.val = e.symm (centerSign pq) at hq
    rw [← hq]
    apply centralSection S q (by rw [hq]; exact centerCommutes e)
      (by rw [hq]; exact centerSquare e)
    rw [hl]
    intro v
    have ht := tensor_scalar (X := X) (Y := Y) (1,f.symm (centerSign rs)) 1 (-1)
      (fun x ↦ by change X.act 1 x = (1 : ℂ) • x; rw [map_one, one_smul]; rfl)
      (fun y ↦ ((cover_genuine f Y).mp hy y).trans (neg_one_smul ℂ y).symm) v
    rw [one_mul,neg_one_smul] at ht
    exact ht

end BMSZ.Theory.TypeAPacket
