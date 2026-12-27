import CombUnipotent.Cartans.WholeCharts

/-! # Diagonal Cartan charts and the rank zero boundary -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

def toggleSign (n : ℕ) (u : Bool) : SignedPerm (Letters n) :=
  if h : n = 0 then 1 else
    if u then SignedPerm.flip ((⟨0,Nat.pos_of_ne_zero h⟩ : Fin n),false) else 1

theorem toggle_parity {n : ℕ} (hn : n ≠ 0) (u : Bool) :
    parity (toggleSign n u) = if u then -1 else 1 := by
  cases u <;> simp [toggleSign,hn]

variable {c : Component} {P : YoungDiagram} {p : Pair}

def doubled (hp : Ranked c (P,P)) : c.I ≃ Letters P.card :=
  (c.S.chart hp).symm.trans (half _)

def halfEquiv (hp : Ranked c (P,P)) (hf : c.b.full = false) (u : Bool) :
    factorGroup c ≃* even (Letters P.card) :=
  ((parityEquiv hf).trans (evenCongr (doubled hp))).trans (twistEven (toggleSign P.card u))

theorem half_val (hp : Ranked c (P,P)) (hf : c.b.full = false) (u : Bool) (g : factorGroup c) :
    (halfEquiv hp hf u g).val =
      toggleSign P.card u * rename (doubled hp) g.val * (toggleSign P.card u)⁻¹ := rfl

theorem empty_chosen {n : ℕ} (hn : n = 0) (p : Nat.Partition n) (a : Branch) :
    (chosen p a).character = (evenLabel (half _) p p).character := by
  have : IsEmpty (Fin n) := Fintype.card_eq_zero_iff.mp (by simp [hn])
  unfold chosen eigen
  rw [ite_eq_left (Or.inl hn)]
  exact selected_empty true p

theorem half_label (hp : Ranked c (P,P)) (hf : c.b.full = false)
    (u : Bool) (a : Branch) (g : factorGroup c) :
    (atomRep hp u a).character g =
      (chosen (part P) a).character (halfEquiv hp hf u g) := by
  by_cases hn : P.card = 0
  · have hh : ¬Split c (P,P) := fun h ↦ h.2.2 hn
    rw [atom_ordinary hp hh,empty_chosen hn]
    change _ = (Wreath.label (half _) (part P) (part P)).character
      (halfEquiv hp hf u g).val
    rw [half_val,char_conj]
    have he := change_character ((c.S.chart hp).trans (doubled hp)) (half _)
      (pairYoung (part P) (part P))
    exact (bi_rename (c.S.chart hp) (doubled hp) (pairYoung (part P) (part P)) g.val).symm.trans
      (congrFun he _)
  have hs : Split c (P,P) := ⟨hf,rfl,hn⟩
  rw [atom_split hp hs]
  exact chosen_transport (part P) hn a u (toggle_parity hn u) (half_val hp hf u g)

theorem half_source (hp : Ranked c (P,P)) (hf : c.b.full = false) (u : Bool)
    {S : Source} (d : S.K ≃ Letters P.card) (g : factorGroup c) :
    sourceTrace c S g =
      (ind ((rename d).comp S.incl) (characterLine S.χ)).character (halfEquiv hp hf u g).val := by
  rw [ind_rename,half_val,map_mul,map_mul,map_inv,char_conj]
  rw [sourceTrace_eq ((doubled hp).trans d.symm)]
  congr 1

theorem diag_match (hp : Ranked c (P,P)) (hf : c.b.full = false)
    (u : Bool) (a : Branch) (S : Source) :
    Matches (atomRep hp u a) (sourceTrace c S) (diag S P a) := by
  unfold diag
  split
  · next hs =>
    let d := ((half _).symm.trans (S.chart hs)).symm
    exact ⟨halfEquiv hp hf u,half_source hp hf u d,half_label hp hf u a⟩
  · next hn => exact fun g ↦ congrFun (absent_trace hp hn) g

theorem restricted_match (hp : Ranked c p) (hf : c.b.full = false)
    (u : Bool) (a : Branch) (S : Source) :
    Matches (atomRep hp u a) (sourceTrace c S) (restricted S p.1 p.2 a) := by
  obtain ⟨P,Q⟩ := p
  by_cases h : P = Q
  · subst Q
    rw [restricted,ite_eq_left rfl]
    exact diag_match hp hf u a S
  rw [restricted,ite_eq_right h]
  exact off_match hp hf (fun hs ↦ h hs.2.1) u a S

end BMSZ.Counting.Cartans
