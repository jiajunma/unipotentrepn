import CombUnipotent.MYD.ChoiceCandidate

/-!
# A fixed-signature injection criterion using only special paintings

At a given ordered form the two B labels remain separate. Each
painting is evaluated once with empty selection and no determinant
twist. The relative choice test compares the two full orbits.
-/

namespace BMSZ.Construction.FixedAC
open Analysis (Kind)
open DualPart Orbit Counting
open DualPart.Choice (Allowed related)

variable {xs : DualPart} {s : Kind} {z : Signs} {τ σ : PBP} {w v : PPSet} {e f : Fin 2}

def bases (xs : DualPart) (s : Kind) : List PBP :=
  if s = .B then atSelection xs .Bplus ∅ ++ atSelection xs .Bminus ∅
  else atSelection xs (root s) ∅

def specials (xs : DualPart) (s : Kind) (z : Signs) :=
  (bases xs s).filter fun t ↦ decide (t.signature = z)

theorem nodup_specials (xs : DualPart) (s : Kind) (z : Signs) :
    (specials xs s z).Nodup := by
  apply List.Nodup.filter
  unfold bases
  split
  · refine List.nodup_append.mpr ⟨nodup_atSelection _ _ _,nodup_atSelection _ _ _,?_⟩
    intro a ha b hb eq
    subst b
    exact (show RootType.Bplus ≠ .Bminus by decide)
      (((mem_atSelection _ _ _ _).mp ha).1.symm.trans ((mem_atSelection _ _ _ _).mp hb).1)
  · exact nodup_atSelection _ _ _

theorem mem_specials (hr : quaternionic s = false) :
    τ ∈ specials xs s z ↔
      (ordinary τ.γ = s ∧ (τ,∅) ∈ extended xs τ.γ) ∧ τ.signature = z := by
  have ha (γ : RootType) : (τ,∅) ∈ extended xs γ ↔ τ ∈ atSelection xs γ ∅ := by
    rw [extended_iff]
    exact and_iff_left (Finset.mem_powerset.mpr (Finset.empty_subset _))
  rw [← mem_raw hr,specials,List.mem_filter,decide_eq_true_eq,bases,raw]
  split <;> simp only [List.mem_append,ha]

theorem allowed_iff (hk : ordinary τ.γ = s) :
    Allowed xs τ.γ e ↔ e.val < twists xs s := by
  subst s
  unfold Allowed twists
  cases hg : τ.γ <;> simp only [PBP.IsB,ordinary] <;> split_ifs <;>
    simp_all <;> omega

theorem zero_lt_twists (xs : DualPart) (s : Kind) : 0 < twists xs s := by
  unfold twists
  split <;> decide

theorem base_of_node (hr : quaternionic s = false) (p : AtKind xs s z) :
    p.val.t ∈ specials xs s z :=
  (mem_specials hr).mpr ⟨⟨p.property.1,selection_change p.val.mem (Finset.empty_subset _)⟩,
    p.property.2⟩

theorem base_valid (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (ht : τ ∈ specials xs s z) : OrbitInput xs τ.γ :=
  h.of_ordinary ((root_ordinary hr).trans ((mem_specials hr).mp ht).1.1.symm)

theorem ordinary_inj_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    Function.Injective (ordinaryCycle h hr z) ↔
    ∀ (p q : AtKind xs s z) (e f : Fin 2), e.val < twists xs s → f.val < twists xs s →
      p.val.cycle e = q.val.cycle f → p = q ∧ e = f := by
  let u := nodeEquiv h hr z
  constructor
  · intro hi p q a b ha hb hc
    let i : Fin (twists xs s) := ⟨a.val,ha⟩
    let j : Fin (twists xs s) := ⟨b.val,hb⟩
    have he : ordinaryCycle h hr z (u.symm p,i) = ordinaryCycle h hr z (u.symm q,j) := by
      change (u (u.symm p)).val.cycle (i.castLE _) = (u (u.symm q)).val.cycle (j.castLE _)
      rw [u.apply_symm_apply,u.apply_symm_apply]
      exact hc
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hi he)
    exact ⟨u.symm.injective h₁,Fin.ext (congrArg (@Fin.val (twists xs s)) h₂)⟩
  · rintro hi ⟨a,i⟩ ⟨b,j⟩ hc
    obtain ⟨h₁,h₂⟩ := hi (u a) (u b) (i.castLE (twists_le xs s))
      (j.castLE (twists_le xs s)) i.isLt j.isLt hc
    exact Prod.ext (u.injective h₁) (Fin.ext (congrArg (@Fin.val 2) h₂))

/-- Two bases are compared using the candidate inferred from the right-hand one. -/
theorem specials_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    Function.Injective (ordinaryCycle h hr z) ↔
    ∀ σ ∈ specials xs s z, ∀ τ ∈ specials xs s z,
      related xs τ.γ (σ.cycle ∅) (τ.cycle ∅) = true → σ = τ := by
  rw [ordinary_inj_iff]
  constructor
  · intro hi σ hσ τ hτ hc
    obtain ⟨⟨kk,hs⟩,hk⟩ := (mem_specials hr).mp hσ
    obtain ⟨⟨kl,ht⟩,hl⟩ := (mem_specials hr).mp hτ
    have hv := base_valid h hr hτ
    obtain ⟨w,e,hw,he,hp⟩ := (Choice.related_cycle_iff hv ht σ).mp hc
    let a : AtKind xs s z := ⟨⟨σ,∅,base_valid h hr hσ,hs⟩,kk,hk⟩
    let b : AtKind xs s z := ⟨⟨τ,w,hv,hw⟩,kl,hl⟩
    have ha : a.val.cycle 0 = b.val.cycle e := by
      change ACResult.realize ((σ.cycle ∅).pre 0) = ACResult.realize ((τ.cycle w).pre e)
      rw [ACResult.pre_zero]
      exact ACResult.realize_perm hp
    have eq := (hi a b 0 e (zero_lt_twists _ _) ((allowed_iff kl).mp he) ha).1
    exact congrArg (fun u : AtKind xs s z ↦ u.val.t) eq
  · intro hi p q i j hi' hj' hc
    have hp := (allowed_iff p.property.1).mpr hi'
    have hq := (allowed_iff q.property.1).mpr hj'
    have ho : ordinary p.val.t.γ = ordinary q.val.t.γ :=
      p.property.1.trans q.property.1.symm
    have hr' := Choice.relative q.val.valid ho q.val.mem p.val.mem hq hp hc
    have he := hi _ (base_of_node hr p) _ (base_of_node hr q) hr'
    obtain ⟨⟨a,w,ha,hw⟩,hsa,hza⟩ := p
    obtain ⟨⟨b,v,hb,hv⟩,hsb,hzb⟩ := q
    change a = b at he
    subst b
    obtain ⟨hh,hi⟩ := Prod.mk.inj ((Choice.equal_iff ha hw hv hp hq).mp hc)
    subst v
    exact ⟨rfl,hi⟩

end BMSZ.Construction.FixedAC
