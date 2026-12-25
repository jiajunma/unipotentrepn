import CombUnipotent.MYD.CMQuasi

/-! # The marked diagram statements of Propositions 4.10 and 4.11 at a fixed real form

The identification of admissible geometric data with these diagrams in (9.16)
is separate from the calculation of the maps on diagrams.
-/

namespace ILS
open BMSZ.Orbit.SYD

/-- Forget the signs of the marks without choosing a length for the list. -/
def MarkedPoint.forget (x : MarkedPoint) (i : ℕ) := absPair (x.val i)

theorem forget_marked (E : ILS) : MarkedPoint.forget E.marked = E.signedRows := by
  funext i; exact (signedRows_eq E i).symm

end ILS

namespace ACResult
open ILS
variable {L : ACResult} {E F : ILS}

/-- Distinct support points of the integral cycle have different signed diagrams. -/
theorem support_inj (h : L.IsMultiplicityFree) :
    Set.InjOn MarkedPoint.forget (↑L.realize.support : Set MarkedPoint) := by
  intro x hx y hy he
  obtain ⟨r,hr,rfl⟩ := (mem_realize h.1 x).mp hx
  obtain ⟨s,hs,rfl⟩ := (mem_realize h.1 y).mp hy
  rw [forget_marked,forget_marked] at he
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hr
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hs
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact (List.pairwise_iff_getElem.mp h.2 i j hi hj hl he).elim
  · rfl
  · exact (List.pairwise_iff_getElem.mp h.2 j i hj hi hl he.symm).elim

theorem singleton_eq (hl : E.length = F.length)
    (he : realize [(1,E)] = realize [(1,F)]) : E = F := by
  have h : ∀ G : ILS, UnitCoeffs [(1,G)] := fun _ _ hr ↦ by simp at hr; subst_vars; rfl
  have hw : ∀ G : ILS, Width [(1,G)] G.length := fun _ _ hr ↦ by simp at hr; subst_vars; rfl
  have hp := (realize_eq_iff_perm (h E) (h F) (hw E) (by rw [hl]; exact hw F)).mp he
  simpa using hp

end ACResult

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {γ : RootType} {b : Bool} {τ : PBP} {w : PPSet}
  {s t : ℕ × ℕ} {L : ILS.MarkedCycle}

/-- Single admissible marked diagrams with the prescribed shape and signature. -/
def DiagramFibre (dp : DualPart) (γ : RootType) (s : ℕ × ℕ) : Set ILS.MarkedCycle :=
  {L | ∃ E, IsDiagram dp γ E ∧ E.sign = intPair s ∧ ACResult.realize [(1,E)] = L}

/-- Proposition 4.10 on the combinatorial model. -/
theorem prop_4_10 (h : OrbitInput dp γ) (ht : (τ,w) ∈ extended dp γ) :
    (τ.cycle w).realize ≠ 0 ∧
    Set.InjOn ILS.MarkedPoint.forget (↑(τ.cycle w).realize.support : Set ILS.MarkedPoint) ∧
    ∀ x ∈ (τ.cycle w).realize.support, (τ.cycle w).realize x = 1 ∧
      ∃ E, IsDiagram dp γ E ∧ E.sign = intPair τ.classicalSpace.gradingSignature ∧ E.marked = x := by
  obtain ⟨hn,hu⟩ := integral_cycle h ht
  have ha := τ.cycle_multiplicity w
  refine ⟨hn,ACResult.support_inj ha,?_⟩
  intro x hx
  obtain ⟨r,hr,he⟩ := (ACResult.mem_realize ha.1 x).mp hx
  exact ⟨hu x hx,r.2,cycle_diagram h ht hr,by rw [τ.gradingSignature_eq]; exact
    (τ.cycle_valid_sign w r hr).2,he⟩

theorem fibre_unique (ha : L ∈ DiagramFibre dp γ s) (hb : L ∈ DiagramFibre dp γ t) : s = t := by
  obtain ⟨E,hE,se,rfl⟩ := ha
  obtain ⟨F,hF,sf,he⟩ := hb
  obtain rfl := ACResult.singleton_eq (hF.width.trans hE.width.symm) he
  simpa [intPair,Prod.ext_iff] using se.symm.trans sf

theorem fibre_bijOn {α : Type} {f : α → ILS.MarkedCycle} (g : α → ℕ × ℕ)
    (hi : Function.Injective f) (hr : Set.range f = DiagramSet dp γ)
    (hm : ∀ x, f x ∈ DiagramFibre dp γ (g x)) (s : ℕ × ℕ) :
    Set.BijOn f {x | g x = s} (DiagramFibre dp γ s) := by
  refine ⟨fun x hx ↦ (show g x = s from hx) ▸ hm x,hi.injOn,?_⟩
  intro L hL
  have h' : L ∈ Set.range f := by
    rw [hr]
    obtain ⟨E,hE,_,he⟩ := hL
    exact ⟨E,hE,he⟩
  obtain ⟨x,rfl⟩ := h'
  exact ⟨x,fibre_unique (hm x) hL,rfl⟩

/-- Both B labels are present. The sign bit acts on every term by determinant. -/
theorem prop_4_11_bd (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (hq : Quasi dp (bdLabel b)) (s : ℕ × ℕ) :
    Set.BijOn (bdCycle dp b) {a | a.1.val.1.classicalSpace.gradingSignature = s}
      (DiagramFibre dp (bdLabel b) s) := by
  obtain ⟨hi,hr⟩ := prop_11_15 h hn hq
  refine fibre_bijOn (fun a ↦ a.1.val.1.classicalSpace.gradingSignature) hi hr ?_ s
  rintro ⟨t,e⟩
  obtain ⟨E,he,hd⟩ := t.prop.singleton h hq
  refine ⟨_,hd.det (bd_orthogonal (b := b) rfl) e,?_,?_⟩
  · rw [ILS.innerPreTwist_sign,PBP.gradingSignature_eq]
    exact (t.val.1.cycle_valid_sign t.val.2 (1,E) (by rw [he]; simp)).2
  · unfold bdCycle; dsimp only; rw [he]; rfl

theorem zero_D_cycle (h : OrbitInput [] .D) :
    Function.Injective (cmCycle [] .D) ∧ Set.range (cmCycle [] .D) = DiagramSet [] .D := by
  have ha {τ : PBP} {w : PPSet} (ht : (τ,w) ∈ extended [] .D) : τ = emptyD ∧ w = ∅ := by
    obtain ⟨ht,hw⟩ := extended_iff.mp ht
    exact BDParam.empty_D ⟨ht,hw⟩ h
  have hm : (emptyD,∅) ∈ extended [] .D :=
    extended_iff.mpr ⟨emptyD_mem,by simp [selections_empty]⟩
  have he : emptyD.cycle ∅ = [(1,[])] := emptyD.cycle_empty _ (emptyD.depth_zero.mpr ⟨rfl,rfl⟩)
  constructor
  · rintro ⟨⟨τ,w⟩,ht⟩ ⟨⟨σ,v⟩,hs⟩ _
    obtain ⟨rfl,rfl⟩ := ha ht
    obtain ⟨rfl,rfl⟩ := ha hs
    rfl
  · ext L
    constructor
    · rintro ⟨⟨⟨τ,w⟩,ht⟩,rfl⟩
      obtain ⟨rfl,rfl⟩ := ha ht
      exact ⟨[],cycle_diagram h hm (r := (1,[])) (by rw [he]; simp),congrArg ACResult.realize he.symm⟩
    · rintro ⟨E,hE,rfl⟩
      rw [hE.nil_of_base h rfl]
      exact ⟨⟨_,hm⟩,congrArg ACResult.realize he⟩

/-- The cases with no extra bit, including the empty orthogonal space. -/
theorem prop_4_11_other (h : OrbitInput dp γ)
    (hm : (γ = .C ∨ γ = .M) ∨ (γ = .D ∧ dp = [])) (hq : Quasi dp γ) (s : ℕ × ℕ) :
    Set.BijOn (cmCycle dp γ) {a | a.val.1.classicalSpace.gradingSignature = s}
      (DiagramFibre dp γ s) := by
  have hh : Function.Injective (cmCycle dp γ) ∧ Set.range (cmCycle dp γ) = DiagramSet dp γ := by
    rcases hm with hm|⟨rfl,rfl⟩
    · exact prop_11_17_c h hm hq
    · exact zero_D_cycle h
  refine fibre_bijOn (fun a ↦ a.val.1.classicalSpace.gradingSignature) hh.1 hh.2 ?_ s
  rintro ⟨⟨τ,w⟩,ht⟩
  obtain ⟨E,he,hd⟩ := hq.singleton h ht
  refine ⟨E,hd,?_,congrArg ACResult.realize he.symm⟩
  rw [PBP.gradingSignature_eq]
  exact (τ.cycle_valid_sign w (1,E) (by rw [he]; simp)).2

end DualPart
