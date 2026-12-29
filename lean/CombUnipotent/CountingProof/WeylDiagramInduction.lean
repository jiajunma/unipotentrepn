import CombUnipotent.CountingProof.WeylBranchInduction
import CombUnipotent.CountingProof.WeylLifts
import CombUnipotent.Specht.ChoiceLabel
import CombUnipotent.Specht.Source

/-!
# The modules of Counting (8.10) on a pair of Young diagrams

The odd coset acts in positive rank only. On a diagonal pair the chosen
branch is the eigenspace determined by the orientation of the paired model.
-/

noncomputable section
namespace BMSZ.Counting.Induction
open Equiv Representation Wreath SignedPerm Paired
open DualPart.Weyl
open scoped Classical

variable {K : Type} [Fintype K] (p : Pair) (h : Bad.rank p = Fintype.card K)

def chart (h : Bad.rank p = Fintype.card K) : Fin p.1.card ⊕ Fin p.2.card ≃ K :=
  Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; exact h)

/-- The ordered full-group representation. -/
def ordered (h : Bad.rank p = Fintype.card K) : FDRep ℂ (SignedPerm K) :=
  FDRep.of (Wreath.label (chart p h) (Source.part p.1) (Source.part p.2))

/-- The even-group representation. There is only one label in rank zero. -/
def component (h : Bad.rank p = Fintype.card K) (b : Branch) : FDRep ℂ (even K) :=
  if Fintype.card K = 0 then
    FDRep.of ((ordered p h).ρ.comp (even K).subtype)
  else if e : p.1 = p.2 then
    let r : K ≃ Doubled (Fin p.1.card) :=
      (chart (p.1,p.1) (by rw [← h]; simp [Bad.rank,e])).symm.trans (half _)
    FDRep.of (Wreath.branch (youngMetric (Source.part p.1)) r (Wreath.eigen p.1.card b))
  else
    FDRep.of ((ordered p h).ρ.comp (even K).subtype)

theorem rank_swap : Bad.rank p.swap = Bad.rank p := Nat.add_comm _ _

theorem component_zero [IsEmpty K] (b : Branch) :
    Nonempty ((ind (even K).subtype (component p h b).ρ).Equiv (ordered p h).ρ) := by
  rw [component,ite_eq_left (Fintype.card_eq_zero (α := K))]
  exact even_zero (ordered p h).ρ

theorem component_diagonal (b : Branch) (hd : p.1 = p.2) :
    Nonempty ((ind (even K).subtype (component p h b).ρ).Equiv (ordered p h).ρ) := by
  rcases isEmpty_or_nonempty K with hk|hk
  · exact component_zero p h b
  obtain ⟨P,Q⟩ := p
  change P = Q at hd
  subst Q
  rw [component,ite_eq_right (Fintype.card_ne_zero),dite_eq_left rfl]
  exact branch_ind (Source.part P) (chart (P,P) h)
    ((chart (P,P) h).symm.trans (half _)) (Wreath.eigen P.card b) (eigen_cases _ _)

theorem nonempty_of_distinct (h : Bad.rank p = Fintype.card K) (hd : p.1 ≠ p.2) :
    Nonempty K := by
  by_contra! hn
  have he := Fintype.card_eq_zero (α := K)
  unfold Bad.rank YoungDiagram.card at h
  apply hd
  apply YoungDiagram.ext
  exact (Finset.card_eq_zero.mp (show p.1.cells.card = 0 by omega)).trans
    (Finset.card_eq_zero.mp (show p.2.cells.card = 0 by omega)).symm

theorem component_pair (b : Branch) (hd : p.1 ≠ p.2) :
    Nonempty ((ind (even K).subtype (component p h b).ρ).Equiv
      (Representation.prod (ordered p h).ρ (ordered p.swap ((rank_swap p).trans h)).ρ)) := by
  have hk := nonempty_of_distinct p h hd
  rw [component,ite_eq_right Fintype.card_ne_zero,dite_eq_right hd]
  exact pair_ind (chart p h) (Source.part p.1) (Source.part p.2)
    (chart p.swap ((rank_swap p).trans h))

omit [Fintype K] in
theorem zero_letter [IsEmpty K] (g : SignedPerm K) : g = 1 :=
  SignedPerm.ext (Equiv.ext (fun x ↦ isEmptyElim x)) (funext fun x ↦ isEmptyElim x)

/-- At the empty diagram the Specht space is the unit line. -/
theorem ordered_zero [IsEmpty K] :
    Nonempty (Representation.Equiv (ordered p h).ρ (trivial ℂ (SignedPerm K) ℂ)) := by
  let σ : Representation ℂ (SignedPerm K) (ordered p h).V := (ordered p h).ρ
  let : σ.IsIrreducible := label_simple _ _ _
  have := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (SignedPerm K)) σ.asModule
  have : Nontrivial (ordered p h).V := σ.asModuleEquiv.injective.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0 : (ordered p h).V)
  let f : (trivial ℂ (SignedPerm K) ℂ).IntertwiningMap σ :=
    ⟨LinearMap.toSpanSingleton ℂ _ v,fun g ↦ by rw [zero_letter g,map_one,map_one]; rfl⟩
  have hf : f ≠ 0 := by
    intro he
    apply hv
    have z := DFunLike.congr_fun he (1 : ℂ)
    change (1 : ℂ) • v = 0 at z
    rwa [one_smul] at z
  have hi : Function.Injective f := smul_left_injective ℂ hv
  exact ⟨(f.ofBijective ⟨hi,(IsIrreducible.surjective_or_eq_zero f).resolve_right hf⟩).symm⟩

theorem component_unit [IsEmpty K] (b : Branch) :
    Nonempty ((ind (even K).subtype (component p h b).ρ).Equiv
      (trivial ℂ (SignedPerm K) ℂ)) := by
  obtain ⟨u⟩ := component_zero p h b
  obtain ⟨v⟩ := ordered_zero p h
  exact ⟨u.trans v⟩

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The notation in Lemma 8.4 suppresses the trivial good factor.
We realize the remaining representation by pullback to the product. -/
def outerUnit (K : Type) [Group K] (α : Representation ℂ G V) :
    (outer α (trivial ℂ K ℂ)).Equiv (α.comp (MonoidHom.fst G K)) :=
  Representation.TensorProduct.rid ℂ (α.comp (MonoidHom.fst G K))

theorem outerUnit_apply (K : Type) [Group K] (α : Representation ℂ G V) (v : V) (z : ℂ) :
    outerUnit K α (TensorProduct.tmul ℂ v z) = z • v := rfl

theorem ordered_simple : Representation.IsIrreducible (ordered p h).ρ :=
  label_simple _ _ _

theorem component_simple (b : Branch) :
    Representation.IsIrreducible (component p h b).ρ := by
  rcases isEmpty_or_nonempty K with hk|hk
  · rw [component,ite_eq_left (Fintype.card_eq_zero (α := K))]
    exact simple_of_end _ (empty_pair (chart p h) (Source.part p.1) (Source.part p.2))
  rw [component,ite_eq_right Fintype.card_ne_zero]
  by_cases hd : p.1 = p.2
  · rw [dite_eq_left hd]
    let r : K ≃ Doubled (Fin p.1.card) :=
      (chart (p.1,p.1) (by rw [← h]; simp [Bad.rank,hd])).symm.trans (half _)
    exact simple_reindex (evenCongr r) _ (chosen_simple (Source.part p.1) b)
  · rw [dite_eq_right hd]
    exact even_simple (chart p h) (Source.part p.1) (Source.part p.2) (by simpa using hd)

/-- The character used to distinguish I from II is tested on the
Cartan-conjugate embedding, transported to the chosen coordinates. -/
theorem component_test [Nonempty K] (P : YoungDiagram)
    (e : Bad.rank (P,P) = Fintype.card K) (b : Branch) :
    let r := (chart (P,P) e).symm.trans (half _)
    inducedMultiplicity ((evenCongr r).symm.toMonoidHom.comp (intoStar (Fin P.card)))
      eta (component (P,P) e b).ρ = if b = .I then 1 else 0 := by
  have hn : P.card ≠ 0 := by
    change P.card + P.card = _ at e
    have := Fintype.card_pos (α := K)
    omega
  let r := (chart (P,P) e).symm.trans (half _)
  rw [component,ite_eq_right Fintype.card_ne_zero,dite_eq_left rfl]
  change inducedMultiplicity ((evenCongr r).symm.toMonoidHom.comp (intoStar (Fin P.card)))
    eta (Wreath.branch (youngMetric (Source.part P)) r (Wreath.eigen P.card b)) = _
  have he := chosen_test (Source.part P) b
  simp only [hn,false_or] at he
  rw [← he]
  apply Nat.cast_injective (R := ℂ)
  rw [mean_mult,mean_mult]
  simp only [branch_trace,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.apply_symm_apply]

theorem component_twist [Nonempty K] (b : Branch) (hd : p.1 ≠ p.2) :
    Nonempty ((ind (even K).subtype (component p h b).ρ).Equiv
      (Representation.prod (ordered p h).ρ (twist parity (ordered p h).ρ))) := by
  rw [component,ite_eq_right Fintype.card_ne_zero,dite_eq_right hd]
  exact even_ind (ordered p h).ρ

theorem component_swap (b : Branch) :
    Nonempty (Representation.Equiv (component p h b).ρ
      (component p.swap ((rank_swap p).trans h) b).ρ) := by
  by_cases hd : p.1 = p.2
  · obtain ⟨P,Q⟩ := p
    change P = Q at hd
    subst Q
    exact ⟨Representation.Equiv.refl _⟩
  have hk := nonempty_of_distinct p h hd
  rw [component,component,ite_eq_right Fintype.card_ne_zero,
    ite_eq_right Fintype.card_ne_zero,dite_eq_right hd,dite_eq_right (show p.swap.1 ≠ p.swap.2 from Ne.symm hd)]
  exact even_swap (chart p h) (Source.part p.1) (Source.part p.2)
    (chart p.swap ((rank_swap p).trans h)) (by simpa using hd)

end BMSZ.Counting.Induction
