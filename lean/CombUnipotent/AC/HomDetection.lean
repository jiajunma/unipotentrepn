import CombUnipotent.AC.HomRectangle

/-!
# Joint highest lines detect operators on rectangular polynomials

Take a coefficient of least height in the image. Its Fischer representative
is killed by both sets of raising directions. Testing on the representative
itself gives the orthogonal-complement argument of AH5 without choosing
irreducible summands.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Module MvPolynomial
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open scoped Classical ComplexConjugate

variable {ι α : Type} [Fintype ι] [Fintype α]

def HasFischerAdjoint (T : End ℂ (Poly ι)) : Prop :=
  ∀ q, ∃ p, ∀ v, pairing (T v) q = pairing v p

theorem right_ext {p q : Poly ι} (h : ∀ v, pairing v p = pairing v q) : p = q := by
  apply BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer.ext
  intro v
  rw [← Fischer.star,← Fischer.star v q,h]

def heightOf (w : ι → ℕ) (m : ι →₀ ℕ) : ℕ := ∑ i, w i * m i

variable {T : End ℂ (Poly ι)} {m : ι →₀ ℕ} {p : Poly ι}

theorem minimal_raising {w : ι → ℕ}
    (hmin : ∀ v d, (T v).coeff d ≠ 0 → heightOf w m ≤ heightOf w d)
    (hp : ∀ v, pairing (T v) (monomial m 1) = pairing v p)
    (u v : α → ι) (huv : ∀ a, w (u a) < w (v a))
    (hc : ∀ x, T (direction v u x) = direction v u (T x)) :
    direction u v p = 0 := by
  apply right_ext
  intro x
  have he (a : α) : (pderiv (u a) (T x) * X (v a)).coeff m = 0 := by
    by_contra hn
    obtain ⟨d,hd,h⟩ := preceding_term w (huv a) hn
    exact (hmin x d hd).not_gt h
  rw [← direction_transpose,← hp,hc,basis,zero_right]
  simp only [direction,coeff_sum,he,Finset.sum_const_zero,zero_mul]

theorem minimal_weight
    (hp : ∀ v, pairing (T v) (monomial m 1) = pairing v p)
    (u : α → ι) (hc : ∀ x, T (direction u u x) = direction u u (T x)) :
    direction u u p = (↑(∑ a, m (u a)) : ℂ) • p := by
  apply right_ext
  intro x
  rw [← direction_transpose,← hp,hc,smul_right,← hp,basis,basis,direction_coeff,
    map_natCast]
  ring

theorem lowest_test (w : ι → ℕ) (ha : HasFischerAdjoint T) (hn : T ≠ 0) :
    ∃ m, (∀ v d, (T v).coeff d ≠ 0 → heightOf w m ≤ heightOf w d) ∧
      ∃ p, p ≠ 0 ∧ ∀ v, pairing (T v) (monomial m 1) = pairing v p := by
  let S := {m : ι →₀ ℕ | ∃ v, (T v).coeff m ≠ 0}
  have hs : S.Nonempty := by
    by_contra he
    apply hn
    apply LinearMap.ext
    intro v
    apply MvPolynomial.ext
    intro d
    change (T v).coeff d = 0
    exact Classical.byContradiction fun hd ↦ he ⟨d,v,hd⟩
  obtain ⟨m,⟨x,hx⟩,hmin⟩ := (measure (heightOf w)).wf.has_min S hs
  obtain ⟨p,hp⟩ := ha (monomial m 1)
  refine ⟨m,fun v d h ↦ le_of_not_gt (hmin d ⟨v,h⟩),p,?_,hp⟩
  intro e
  have h := hp x
  rw [basis,e,zero_right,map_one,mul_one] at h
  exact mul_ne_zero hx (Nat.cast_ne_zero.mpr (weight_pos m).ne') h

theorem highest_test {N n : ℕ} {D : End ℂ (Poly (Fin N × Fin n))}
    (ha : HasFischerAdjoint D)
    (hr : ∀ i j x, D (direction (rowLine i) (rowLine j) x) =
      direction (rowLine i) (rowLine j) (D x))
    (hc : ∀ a b x, D (direction (colLine a) (colLine b) x) =
      direction (colLine a) (colLine b) (D x))
    (hk : ∀ p, p ≠ 0 →
      (∀ i j : Fin N, i < j → direction (rowLine i) (rowLine j) p = 0) →
      (∀ a b : Fin n, a < b → direction (colLine a) (colLine b) p = 0) →
      ∀ (r : Fin N → ℕ) (c : Fin n → ℕ),
      (∀ i, direction (rowLine i) (rowLine i) p = (r i : ℂ) • p) →
      (∀ a, direction (colLine a) (colLine a) p = (c a : ℂ) • p) → D p = 0) :
    D = 0 := by
  by_contra hn
  let w : Fin N × Fin n → ℕ := fun x ↦ x.1.val + x.2.val
  obtain ⟨m,hm,p,hp,h⟩ := lowest_test w ha hn
  have e := hk p hp
    (fun i j hij ↦ minimal_raising hm h (rowLine i) (rowLine j)
      (fun a ↦ Nat.add_lt_add_right hij a.val) (hr j i))
    (fun a b hab ↦ minimal_raising hm h (colLine a) (colLine b)
      (fun i ↦ Nat.add_lt_add_left hab i.val) (hc b a))
    (fun i ↦ ∑ a, m (i,a)) (fun a ↦ ∑ i, m (i,a))
    (fun i ↦ minimal_weight h (rowLine i) (hr i i))
    (fun a ↦ minimal_weight h (colLine a) (hc a a))
  apply nonzero hp
  rw [← h,e,zero_left]

end BMSZ.AC.TypeA
