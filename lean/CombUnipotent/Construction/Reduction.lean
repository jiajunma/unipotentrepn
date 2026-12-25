import CombUnipotent.Construction.Exhaustion
import CombUnipotent.Construction.Count

/-! # From the branching multiplicities to full-group induction in Theorem 2.3 -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {H R S G O : Type}

/-- Inputs to the finite step of Counting §9. The two injections in
(9.5) are kept separate from the map whose bijectivity is in question. -/
structure Factorization (h : DualOrbit xs (root s)) (z : Signs) (ind : H × R → S) : Prop where
  factors : ∃ (B : Type) (small : H → B) (join : B × R → S),
    Function.Injective small ∧ Function.Injective join ∧ ∀ x y, ind (x,y) = join (small x,y)
  gl : Nat.card H = Nat.card (Bad.PAP (badDiagram h) s)
  residual : Multiplicity R (good xs s) s (reduced xs s z)
  branching : Nat.card S = Nat.card (Pieri.Indices h z .I)

variable {h : DualOrbit xs (root s)} {lower : H × R → S}

theorem Factorization.bijective [Finite H] [Finite R] [Finite S]
    (a : Factorization h z lower) (hf : Fits xs s z) : Function.Bijective lower := by
  obtain ⟨B,u,v,hu,hv,he⟩ := a.factors
  exact thm_2_20 h ((relevant_I _ _ _).mpr hf) u v lower hu hv he a.gl
    ((a.residual.card h.good).trans (card_family h.good _).symm)
    (a.branching.trans (Nat.card_congr (Pieri.prop_8_6 h z .I)))

theorem Factorization.connected [Finite S] (a : Factorization h z lower) (hn : ¬Fits xs s z) :
    IsEmpty S :=
  thm_2_20_empty h (mt (relevant_I _ _ _).mp hn)
    (a.branching.trans (Nat.card_congr (Pieri.prop_8_6 h z .I)))

theorem no_induction [Finite S] (h : DualOrbit xs (root s)) (hn : ¬Fits xs s z)
    (c : Clifford O S) (hb : Nat.card S = Nat.card (Pieri.Indices h z .I)) :
    IsEmpty O := by
  have hS := thm_2_20_empty h (mt (relevant_I _ _ _).mp hn)
    (hb.trans (Nat.card_congr (Pieri.prop_8_6 h z .I)))
  exact ⟨fun x ↦ hS.false (c.below x).choose⟩

/-- The general linear part is independent of all the good choices.
In particular this also works when the residual packet has size zero. -/
theorem packet_size {ind : H × G → O} (h : DualOrbit xs (root s)) (hf : Fits xs s z)
    (hb : Function.Bijective ind) (hl : Nat.card H = Nat.card (Bad.PAP (badDiagram h) s))
    (hg : Nat.card G = Nat.card (Labels (good xs s) s (reduced xs s z))) :
    Nat.card O = count xs s z := by
  rw [count_spec h,Induced,ite_eq_left hf,← Nat.card_eq_of_bijective _ hb,
    Nat.card_prod,Nat.card_prod,hl,hg]

/-- No determinant factor. This includes the relevant D* packet. -/
theorem thm_2_3_single [Finite H] [Finite R] [Finite S]
    (a : Factorization h z lower) (hf : Fits xs s z) (ht : twists (good xs s) s = 1) :
    Function.Bijective lower ∧ Nat.card S = count xs s z := by
  have hb := a.bijective hf
  exact ⟨hb,packet_size h hf hb a.gl (by rw [card_labels (dp := good xs s) h.good,ht,one_mul]; exact a.residual.card h.good)⟩

/-- The nontrivial index two case. Saturation, freeness, parabolic
bijectivity and the count are all conclusions. -/
theorem thm_2_3_double [Finite H] [Finite R] [Finite S] [Finite G]
    (a : Factorization h z lower) (hf : Fits xs s z) (ht : twists (good xs s) s = 2)
    {g : Clifford G R} {c : Clifford O S}
    (hn : Clifford.Normalizes c g lower) {ind : H × G → O} (sq : Clifford.Square c g lower ind)
    {f : Labels (good xs s) s (reduced xs s z) → G}
    (hr : Realized h.good (reduced xs s z) f) :
    Function.Bijective f ∧ (∀ x, g.det x ≠ x) ∧ (∀ x, c.det x ≠ x) ∧
      Function.Bijective ind ∧ Nat.card O = count xs s z := by
  have hi : UpperInput G (good xs s) s (reduced xs s z) := by
    rw [UpperInput,ite_eq_right (by omega)]
    exact ⟨R,inferInstance,⟨g⟩,a.residual⟩
  obtain ⟨hb,hc⟩ := thm_3_16_b (xs := good xs s) h.good hi hr
  have hcard : Nat.card G = 2 * Nat.card R := by rw [hc,ht,a.residual.card h.good]; rfl
  have hs := a.bijective hf
  have hp := Clifford.thm_2_3_good hs hn hcard sq
  exact ⟨hb,g.saturated.mp hcard,Clifford.prop_12_1_good hs.2 hn hcard,hp,
    packet_size h hf hp a.gl (Nat.card_eq_of_bijective _ hb).symm⟩

/-- The pure bad-parity case in D, with R the packet for the trivial
residual group. Only the first orientation appears in the bottom row. -/
theorem thm_2_3_oriented [Finite H] [Finite R] [Finite S]
    {hD : DualOrbit xs (root .D)} (hf : Fits xs .D z) (he : ∀ x ∈ xs, x % 2 = 0)
    {c : Clifford O S} (d : c.Oriented)
    {indSO : H × R → {y // d.first y}} (a : Factorization hD z indSO)
    {indO : H × R → O} (hr : ∀ u, c.lies (indO u) (indSO u).val) :
    (∀ x, c.det x = x) ∧ Function.Bijective indO ∧ Nat.card O = count xs .D z := by
  have hb := Clifford.thm_2_3_bad d (a.bijective hf) hr
  have ht : twists (good xs .D) .D = 1 := by
    simp [good,root,very_even_good_empty.mp he,twists]
  refine ⟨d.fixed,hb,packet_size hD hf hb a.gl ?_⟩
  rw [card_labels (dp := good xs .D) hD.good,ht,one_mul]
  exact a.residual.card hD.good

end BMSZ.Construction
