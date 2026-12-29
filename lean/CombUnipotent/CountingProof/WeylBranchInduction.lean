import CombUnipotent.CountingProof.WeylEvenInduction
import CombUnipotent.Specht.BranchSplit

/-!
# Lifting either diagonal branch to the full signed group

Odd permutations of signs exchange the two eigenspaces. The maps here use
the same coordinate change and the same metric as the eta test.
-/

noncomputable section
namespace BMSZ.Counting.Induction
open Equiv Representation Wreath SignedPerm Paired

variable {K I V : Type} [Fintype K] [Fintype I] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ (Perm I) V} (M : Metric ρ)
  (d : K ≃ Doubled I)

abbrev whole (ρ : Representation ℂ (Perm I) V) (d : K ≃ Doubled I) :
    Representation ℂ (SignedPerm K) (frameRep ρ ρ).V :=
  (frames ρ ρ).comp (rename d)

def includePart (a : ℂ) : (packet M a).V →ₗ[ℂ] (frameRep ρ ρ).V :=
  (M.part a).subtype

theorem includePart_eq (a : ℂ) (x : even K) (v : (packet M a).V) :
    includePart M a (Wreath.branch M d a x v) = whole ρ d x.val (includePart M a v) := rfl

/-- On each eigenspace an odd signed permutation gives coordinates on
the other one. -/
theorem branch_bijective (a : ℂ) (ha : a = 1 ∨ a = -1)
    {t : SignedPerm K} (ht : parity t = -1) :
    Function.Bijective ((includePart M a).coprod (whole ρ d t ∘ₗ includePart M a)) := by
  have h : parity (rename d t) = -1 := (parity_rename d t).trans ht
  rcases ha with rfl|rfl
  · exact ((LinearEquiv.prodCongr (LinearEquiv.refl ℂ (M.part 1)) (M.switch h)).trans
      (Submodule.prodEquivOfIsCompl _ _ M.split)).bijective
  · have h' : parity (rename d t)⁻¹ = -1 := (Wreath.parity_inv _).trans h
    let e := ((LinearEquiv.prodCongr (LinearEquiv.refl ℂ (M.part (-1))) (M.switch h').symm).trans
      (Submodule.prodEquivOfIsCompl _ _ M.split.symm))
    have he : (includePart M (-1)).coprod (whole ρ d t ∘ₗ includePart M (-1)) =
        e.toLinearMap := by
      apply LinearMap.ext
      rintro ⟨u,v⟩
      change (u : M.part (-1)).val + action ρ ρ (rename d t) (v : M.part (-1)).val =
        u.val + action ρ ρ (rename d t)⁻¹⁻¹ v.val
      rw [inv_inv]
    rw [he]
    exact e.bijective

def inducedBranch [Nonempty K] (a : ℂ) (ha : a = 1 ∨ a = -1) :
    (ind (even K).subtype (Wreath.branch M d a)).Equiv (whole ρ d) :=
  let h := (signed_cut K).odd
  two _ _ _ (includePart M a) h.choose (cover (odd_double h.choose_spec))
    (includePart_eq M d a) (branch_bijective M d a ha h.choose_spec)

theorem inducedBranch_mk [Nonempty K] (a : ℂ) (ha : a = 1 ∨ a = -1)
    (g : SignedPerm K) (v : (packet M a).V) :
    inducedBranch M d a ha (IndV.mk (even K).subtype (Wreath.branch M d a) g v) =
      whole ρ d g⁻¹ (includePart M a v) :=
  extend_mk _ _ _ _ (includePart_eq M d a) g v

variable {m n : ℕ} (e : Fin m ⊕ Fin n ≃ K) (p : Nat.Partition m) (q : Nat.Partition n)

/-- A model with the character of the prescribed ordered pair is equivalent
to the Specht model. Only the computed endomorphism dimensions are needed. -/
theorem equiv_label (σ : Representation ℂ (SignedPerm K) V)
    (hs : σ.character = (Wreath.label e p q).character) :
    Nonempty (σ.Equiv (Wreath.label e p q)) := by
  have he : Module.finrank ℂ ((Wreath.label e p q).IntertwiningMap (Wreath.label e p q)) = 1 :=
    (label_pair e e p q p q).trans (ite_eq_left ⟨rfl,rfl⟩)
  have h : Module.finrank ℂ (σ.IntertwiningMap σ) = 1 := by
    rw [← he]
    apply Nat.cast_injective (R := ℂ)
    rw [mean_hom,mean_hom,hs]
  apply equiv_of_pair _ _ (simple_of_end _ h) (label_simple e p q)
  rw [← hom_same_char σ _ _ hs,h]
  exact Nat.one_pos

theorem twist_equiv (f : Fin n ⊕ Fin m ≃ K) :
    Nonempty ((twist parity (Wreath.label e p q)).Equiv (Wreath.label f q p)) :=
  equiv_label f q p _ (switch_label e f p q)

theorem whole_equiv (f : Fin n ⊕ Fin n ≃ K) (r : K ≃ Doubled (Fin n)) :
    Nonempty ((whole (young q) r).Equiv (Wreath.label f q q)) := by
  apply equiv_label
  funext g
  change (frames (young q) (young q)).character (rename r g) =
    (bi f (pairYoung q q)).character g
  rw [← frame_character (f.trans r) q q]
  exact bi_rename f r (pairYoung q q) g

theorem branch_ind [Nonempty K] (f : Fin n ⊕ Fin n ≃ K) (r : K ≃ Doubled (Fin n))
    (a : ℂ) (ha : a = 1 ∨ a = -1) :
    Nonempty ((ind (even K).subtype (Wreath.branch (youngMetric q) r a)).Equiv
      (Wreath.label f q q)) := by
  obtain ⟨u⟩ := whole_equiv q f r
  exact ⟨(inducedBranch (youngMetric q) r a ha).trans u⟩

variable {G U W : Type} [Group G] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

def prodRight (α : Representation ℂ G U) {β : Representation ℂ G V} {γ : Representation ℂ G W}
    (b : β.Equiv γ) : (α.prod β).Equiv (α.prod γ) :=
  Representation.Equiv.mk (LinearEquiv.prodCongr (LinearEquiv.refl ℂ U) b.toLinearEquiv) (by
    intro g
    apply LinearMap.ext
    rintro ⟨u,v⟩
    exact Prod.ext rfl (LinearMap.congr_fun (b.toIntertwiningMap.isIntertwining' g) v))

omit [FiniteDimensional ℂ V] in
theorem prodRight_apply (α : Representation ℂ G U) {β : Representation ℂ G V}
    {γ : Representation ℂ G W} (b : β.Equiv γ) (u : U) (v : V) :
    prodRight α b (u,v) = (u,b v) := rfl

/-- In the off-diagonal case the source is the unordered label. For a
diagonal pair this formula concerns its entire restriction, including
both summands. -/
theorem pair_ind [Nonempty K] (f : Fin n ⊕ Fin m ≃ K) :
    Nonempty ((ind (even K).subtype (evenLabel e p q)).Equiv
      ((Wreath.label e p q).prod (Wreath.label f q p))) := by
  obtain ⟨a⟩ := even_ind (Wreath.label e p q)
  obtain ⟨b⟩ := twist_equiv e p q f
  exact ⟨a.trans (prodRight _ b)⟩

end BMSZ.Counting.Induction
