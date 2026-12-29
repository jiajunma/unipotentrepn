import CombUnipotent.Cartans.RealMatrixPacketRegularCharacters

/-! # Detecting double cells by translation out of a singular block -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit

open Module Representation Wall Finset

section Average

variable {G H V I : Type} [Group G] [Group H] [Finite H] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (φ : H →* G)

abbrev reynolds := parSum (ρ.comp φ) ⊤

/-- A double cell contributes to the stabilizer exactly when its averaging
matrix is nonzero. No irreducibility assumption on the cell is made. -/
theorem detects [FiniteDimensional ℂ V] (b : Basis I ℂ V) :
    inducedMultiplicity φ 1 ρ ≠ 0 ↔
      ∃ i j, b.repr (reynolds ρ φ (b i)) j ≠ 0 := by
  rw [inducedMultiplicity_eq,← Nat.pos_iff_ne_zero,finrank_pos_iff]
  constructor
  · intro h
    let := h
    obtain ⟨v,hv⟩ := exists_ne (0 : characterSpace 1 (ρ.comp φ))
    by_contra! hz
    have h0 : reynolds ρ φ = 0 := by
      apply b.ext
      intro i
      apply b.repr.injective
      ext j
      simpa using hz i j
    let := Fintype.ofFinite (⊤ : Subgroup H)
    have hfix (s : (⊤ : Subgroup H)) : (ρ.comp φ) s.val v.val = v.val := by
      simpa using v.prop s.val
    have hsum : reynolds ρ φ v.val =
        (Nat.card (⊤ : Subgroup H) : ℂ) • v.val := by
      rw [reynolds,par_apply]
      simp only [hfix,sum_const,card_univ,Nat.card_eq_fintype_card,Nat.cast_smul_eq_nsmul]
    rw [h0,LinearMap.zero_apply] at hsum
    exact hv (Subtype.ext ((smul_eq_zero.mp hsum.symm).resolve_left
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')))
  · rintro ⟨i,j,h⟩
    have he : reynolds ρ φ (b i) ∈ characterSpace 1 (ρ.comp φ) := by
      intro s
      rw [MonoidHom.one_apply,one_smul]
      exact par_left (ρ.comp φ) ⊤ ⟨s,Subgroup.mem_top _⟩ (b i)
    refine ⟨⟨_,he⟩,0,fun e ↦ h ?_⟩
    have hh : reynolds ρ φ (b i) = 0 := congrArg Subtype.val e
    simp [hh]

theorem reaches (b : Basis I ℂ V) {k l : I} (h : b.repr (reynolds ρ φ (b k)) l ≠ 0) :
    edge ρ b k l := by
  let := Fintype.ofFinite (⊤ : Subgroup H)
  by_contra hn
  apply h
  change b.coord l _ = 0
  rw [reynolds,par_apply,map_sum]
  exact sum_eq_zero fun s _ ↦ by_contra fun hs ↦ hn ⟨φ s.val,hs⟩

end Average

variable {P : Packet} {D : P.Rows}

abbrev Vertex (D : P.Rows) := Σ z, D.highest.K z

abbrev rightAction (D : P.Rows) := rhs (realize D.highest.Y)

abbrev block (D : P.Rows) (z : D.highest.C) := rhs (realize (D.highest.Q z))

def family (D : P.Rows) (k : Vertex D) := P.family (D.highest.order.label k.1)

theorem entry (D : P.Rows) (z : D.highest.C) (i j : D.highest.K z) :
    D.highest.c.repr (reynolds (rightAction D) P.φ (D.highest.c ⟨z,i⟩)) ⟨z,j⟩ =
      (D.highest.d z).repr (reynolds (block D z) P.φ (D.highest.d z i)) j := by
  let := Fintype.ofFinite (⊤ : Subgroup P.H)
  change D.highest.c.coord ⟨z,j⟩ _ = (D.highest.d z).coord j _
  rw [reynolds,reynolds,par_apply,par_apply,map_sum,map_sum]
  exact sum_congr rfl fun h _ ↦
    (D.highest.order.rows.total D.highest.order.generates).entry
      (1,P.φ h.val) z j i

theorem occurs (D : P.Rows) (z : D.highest.C) :
    (∃ i j : D.highest.K z,
      D.highest.c.repr (reynolds (rightAction D) P.φ (D.highest.c ⟨z,i⟩)) ⟨z,j⟩ ≠ 0) ↔
      ∃ l, P.res.mult (block D z) l ≠ 0 ∧ weight P.res P.φ l ≠ 0 := by
  simp_rw [entry]
  rw [← detects _ _ (D.highest.d z), P.res.induction]
  constructor
  · intro h
    by_contra! hn
    exact h (sum_eq_zero fun l _ ↦ by
      by_cases hl : P.res.mult (block D z) l = 0
      · rw [hl,zero_mul]
      · rw [show inducedMultiplicity P.φ 1 _ = 0 from hn l hl,mul_zero])
  · rintro ⟨l,hm,hw⟩
    exact ne_of_gt (sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨l,mem_univ _,Nat.pos_of_ne_zero (mul_ne_zero hm hw)⟩)

/-- Translation by a finite dimensional module out of the wall. The regular
fibres are precisely the ones in the packet's primitive-ideal comparison.
Off-block factors are separated by central character. -/
structure Out (E : D.RegularInput) where
  ι : Type
  [finite : Fintype ι]
  [decide : DecidableEq ι]
  Δ : D.highest.R →ₐ[ℂ] Matrix ι ι D.highest.R
  T : Vertex D → Fibre D.highest.R
  tensor (k : Vertex D) : Fibre.Tensor Δ (E.Y k) (T k)
  Other : Type
  other : Other → Fibre D.highest.R
  factors : Vertex D → List (Vertex D ⊕ Other)
  series (k : Vertex D) :
    Series (T k) (Sum.elim D.highest.comparison.B other) ⊤ (factors k)
  separates (e : Other) (k : Vertex D) : Separated (other e) (D.highest.comparison.B k)
  simple (k : Vertex D) : (D.highest.comparison.B k).Simple
  formula (k : Vertex D) : reynolds (rightAction D) P.φ (D.highest.c k) =
    ((project (factors k)).map D.highest.c).sum

attribute [instance] Out.finite Out.decide

namespace Out

variable {E : D.RegularInput} (B : Out E)

private theorem supports {I V : Type} [AddCommGroup V] [Module ℂ V]
    (b : Basis I ℂ V) (L : List I) (i : I) :
    i ∈ L ↔ b.repr (L.map b).sum i ≠ 0 := by
  rw [counted,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,List.count_pos_iff]

theorem mem (k l : Vertex D) :
    l ∈ project (B.factors k) ↔
      D.highest.c.repr (reynolds (rightAction D) P.φ (D.highest.c k)) l ≠ 0 := by
  rw [B.formula,← supports]

theorem alive {k l : Vertex D} (h : l ∈ project (B.factors k)) :
    Nontrivial (E.Y k).V := by
  have ht : (B.T k).ann ≤ (D.highest.comparison.B l).ann :=
    (B.series k).lower _ (mem_project.mp h)
  by_contra hz
  have hz' : Subsingleton (E.Y k).V := not_nontrivial_iff_subsingleton.mp hz
  have h1 : (1 : D.highest.R) ∈ (B.T k).ann :=
    ((B.tensor k).entries _).mpr fun _ _ ↦ Annihilator.mem.mpr fun _ ↦ Subsingleton.elim _ _
  obtain ⟨v,hv⟩ := @exists_ne _ (B.simple l).1 (0 : (D.highest.comparison.B l).V)
  have hv' := Annihilator.mem.mp (ht h1) v
  rw [map_one] at hv'
  exact hv hv'

theorem right_step {k l : Vertex D} (h : l ∈ project (B.factors k)) :
    reach (realize D.highest.Y) D.highest.c k l :=
  (mixed _ k l).mp (.single (Or.inr (reaches _ _ _ ((B.mem k l).mp h))))

/-- One application of primeness to the whole translation series. -/
theorem transfer {k t : Vertex D} (h : (E.Y k).ann ≤ (E.Y t).ann)
    (ht : (B.T t).ann ≤ (D.highest.comparison.B t).ann) :
    ∃ l ∈ project (B.factors k), reach (lhs (realize D.highest.Y)) D.highest.c l t := by
  have he : (B.T k).ann ≤ (B.T t).ann := by
    intro x hx
    exact ((B.tensor t).entries x).mpr fun i j ↦ h (((B.tensor k).entries x).mp hx i j)
  obtain ⟨l | e,hl,hle⟩ := (B.series k).upper (B.simple t) (he.trans ht)
  · exact ⟨l,mem_project.mpr hl,(D.highest.comparison.order l t).mp hle⟩
  · exact ((B.separates e t).exclude (B.simple t) hle).elim

/-- At the maximal primitive ideal, the highest weight module on the regular
side is a quotient of translation out, as given by adjunction. -/
structure Maximal where
  t : Vertex D
  greatest (k : Vertex D) : Nontrivial (E.Y k).V → (E.Y k).ann ≤ (E.Y t).ann
  U : Submodule ℂ (B.T t).V
  head : Factor (B.T t) (D.highest.comparison.B t) U ⊤

namespace Maximal

variable {B} (M : B.Maximal)

theorem reaches_top (k : Vertex D) (h : Nontrivial (E.Y k).V) :
    reach (realize D.highest.Y) D.highest.c k M.t := by
  obtain ⟨l,hl,hlt⟩ := B.transfer (M.greatest k h) M.head.ann
  exact (B.right_step hl).trans ((mixed _ l M.t).mp (left_both hlt))

/-- A return factor in the same double cell as the maximal ideal, obtained
without identifying any Springer or Lusztig label in advance. -/
theorem inside :
    ∃ l ∈ project (B.factors M.t), M.t.1 = l.1 := by
  obtain ⟨l,hl,hlt⟩ := B.transfer le_rfl M.head.ann
  exact ⟨l,hl,(D.highest.order.rows.partition _ _).mp
    ⟨B.right_step hl,(mixed _ l M.t).mp (left_both hlt)⟩⟩

theorem alive_top : Nontrivial (E.Y M.t).V := by
  obtain ⟨_,hl,_⟩ := M.inside
  exact B.alive hl

theorem top_label :
    ∃ l, weight P.res P.φ l ≠ 0 ∧ P.family l = family D M.t := by
  obtain ⟨⟨z,i⟩,hi,he⟩ := M.inside
  change M.t.1 = z at he
  subst z
  have hj := (B.mem _ _).mp hi
  obtain ⟨l,hl,hw⟩ := (occurs D M.t.1).mp ⟨M.t.2,i,hj⟩
  exact ⟨l,hw,(D.highest.order.covers _ _ hl).symm⟩

end Maximal

/-- The reverse occurrence input of Joseph--Barbasch--Vogan, Proposition
3.22(c), used only to locate each irreducible somewhere in the regular module. -/
def Complete (D : P.Rows) : Prop :=
  ∀ l, ∃ z, P.res.mult (block D z) l ≠ 0

include B in
theorem lift (hc : Complete D) (l : P.L) (hw : weight P.res P.φ l ≠ 0) :
    ∃ k : Vertex D, Nontrivial (E.Y k).V ∧ P.family l = family D k := by
  obtain ⟨z,hz⟩ := hc l
  obtain ⟨i,j,he⟩ := (occurs D z).mpr ⟨l,hz,hw⟩
  exact ⟨⟨z,i⟩,B.alive ((B.mem _ _).mpr he),(D.highest.order.covers _ _ hz).symm⟩

end Out

end BMSZ.Theory.Packet.Source
