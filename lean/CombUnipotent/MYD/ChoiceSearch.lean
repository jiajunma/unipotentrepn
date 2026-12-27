import CombUnipotent.MYD.ChoiceFixed

/-!
# Fixed-signature collision search without enumerating primitive subsets

The table stores just the unselected cycle of each special painting.
Each pair of distinct paintings needs one candidate. A successful
comparison supplies the selection and determinant bit of the second
painting, with the first painting left unselected.
-/

namespace BMSZ.Construction.FixedAC
open Analysis (Kind)
open DualPart Orbit Counting
open DualPart.Choice (Allowed related candidate)

variable {xs : DualPart} {s : Kind} {z : Signs} {τ σ : PBP}

theorem related_symm (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (ha : σ ∈ specials xs s z) (hb : τ ∈ specials xs s z)
    (hc : related xs τ.γ (σ.cycle ∅) (τ.cycle ∅) = true) :
    related xs σ.γ (τ.cycle ∅) (σ.cycle ∅) = true := by
  have hv := base_valid h hr hb
  obtain ⟨⟨hs,hm⟩,_⟩ := (mem_specials hr).mp ha
  obtain ⟨⟨ht,hn⟩,_⟩ := (mem_specials hr).mp hb
  obtain ⟨w,e,hw,he,hp⟩ := (Choice.related_cycle_iff hv hn σ).mp hc
  have h0 : Allowed xs σ.γ 0 := fun h ↦ (h rfl).elim
  apply Choice.relative (base_valid h hr ha) (ht.trans hs.symm) hm hw h0 he
  rw [ACResult.pre_zero]
  exact (ACResult.realize_perm hp).symm

abbrev Cached := PBP × ACResult
abbrev Hit := PBP × PBP × PPSet × Fin 2

def storeBase (t : PBP) : Cached := (t,t.cycle ∅)

def seek (xs : DualPart) : List Cached → Option Hit
  | [] => none
  | a :: l =>
    match l.find? (fun b ↦ related xs b.1.γ a.2 b.2) with
    | none => seek xs l
    | some b => some (a.1,b.1,candidate xs b.1.γ a.2 b.2)

def reduced (xs : DualPart) (s : Kind) (z : Signs) :=
  seek xs ((specials xs s z).map storeBase)

def Tests (xs : DualPart) (l : List PBP) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, related xs b.γ (a.cycle ∅) (b.cycle ∅) = true → a = b

def Found (xs : DualPart) (l : List PBP) (r : Hit) : Prop :=
  r.1 ∈ l ∧ r.2.1 ∈ l ∧ r.1 ≠ r.2.1 ∧
  related xs r.2.1.γ (r.1.cycle ∅) (r.2.1.cycle ∅) = true ∧
  candidate xs r.2.1.γ (r.1.cycle ∅) (r.2.1.cycle ∅) = r.2.2

theorem seek_spec (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (l : List PBP) (hl : l ⊆ specials xs s z) (hn : l.Nodup) :
    match seek xs (l.map storeBase) with
    | none => Tests xs l
    | some r => Found xs l r := by
  induction l with
  | nil => simp [seek,Tests]
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
    have hs : l ⊆ specials xs s z := fun _ hb ↦ hl (List.mem_cons_of_mem _ hb)
    specialize ih hs hn
    rw [List.map_cons,seek]
    cases he : (l.map storeBase).find? (fun b ↦ related xs b.1.γ (storeBase a).2 b.2) with
    | some y =>
      have hy := List.find?_some he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some he)
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hb,fun e ↦ ha ((show a = b from e).symm ▸ hb),hy,rfl⟩
    | none =>
      have hf (b : PBP) (hb : b ∈ l) :
          ¬related xs b.γ (a.cycle ∅) (b.cycle ∅) = true :=
        (List.find?_eq_none.mp he) (storeBase b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
      cases ht : seek xs (l.map storeBase) with
      | some r =>
        rw [ht] at ih
        obtain ⟨h₁,h₂,h₃⟩ := ih
        exact ⟨List.mem_cons_of_mem _ h₁,List.mem_cons_of_mem _ h₂,h₃⟩
      | none =>
        rw [ht] at ih
        intro b hb c hc hp
        rcases List.mem_cons.mp hb with rfl|h₁ <;> rcases List.mem_cons.mp hc with rfl|h₂
        · rfl
        · exact (hf c h₂ hp).elim
        · exact (hf b h₁ (related_symm h hr (hs h₁) (hl List.mem_cons_self) hp)).elim
        · exact ih _ h₁ _ h₂ hp

theorem reduced_spec (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    match reduced xs s z with
    | none => Function.Injective (ordinaryCycle h hr z)
    | some (a,b,w,e) =>
        a ∈ specials xs s z ∧ b ∈ specials xs s z ∧ a ≠ b ∧
        (b,w) ∈ extended xs b.γ ∧ Allowed xs b.γ e ∧
        (a.cycle ∅).Perm ((b.cycle w).pre e) := by
  have ha := seek_spec h hr (specials xs s z) (fun _ hb ↦ hb) (nodup_specials _ _ _)
  unfold reduced
  cases he : seek xs ((specials xs s z).map storeBase) with
  | none =>
    rw [he] at ha
    exact (specials_iff h hr z).mpr ha
  | some r =>
    obtain ⟨a,b,w,e⟩ := r
    rw [he] at ha
    change Found xs _ (a,b,w,e) at ha
    obtain ⟨h₁,h₂,hn,hc,hx⟩ := ha
    change candidate xs b.γ (a.cycle ∅) (b.cycle ∅) = (w,e) at hx
    have hv := Choice.candidate_valid xs b.γ (a.cycle ∅) (b.cycle ∅)
    rw [hx] at hv
    have ht := selection_change ((mem_specials hr).mp h₂).1.2 hv.1
    refine ⟨h₁,h₂,hn,ht,hv.2,?_⟩
    rw [Choice.onList_cycle (base_valid h hr h₂) ht e]
    change related xs b.γ (a.cycle ∅) (b.cycle ∅) = true at hc
    simpa only [related,hx,decide_eq_true_eq] using hc

theorem reduced_none_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) : reduced xs s z = none ↔ run xs s z = .injective := by
  rw [run_injective_iff h hr]
  have hs := reduced_spec h hr z
  cases he : reduced xs s z with
  | none =>
    rw [he] at hs
    exact iff_of_true rfl hs
  | some r =>
    obtain ⟨a,b,w,e⟩ := r
    rw [he] at hs
    obtain ⟨h₁,h₂,hn,hw,hf,hp⟩ := hs
    apply iff_of_false (by simp)
    intro hi
    apply hn
    apply (specials_iff h hr z).mp hi _ h₁ _ h₂
    exact (Choice.related_cycle_iff (base_valid h hr h₂) ((mem_specials hr).mp h₂).1.2 a).mpr
      ⟨w,e,hw,hf,hp⟩

theorem reduced_image {V : Type*} {h : OrbitInput xs (root s)} {f : Labels xs s z → V}
    {ac : V → CycleValue} (hr : quaternionic s = false) (m : CycleModel h z f ac) :
    reduced xs s z = none ↔ Set.InjOn ac (Set.range f) :=
  (reduced_none_iff h hr z).trans (run_iff_image hr m)

theorem reduced_packet {V : Type*} [Finite V] {h : OrbitInput xs (root s)}
    {f : Labels xs s z → V} {ac : V → CycleValue} (hr : quaternionic s = false)
    (m : CycleModel h z f ac) (hi : UpperInput V xs s z) :
    reduced xs s z = none ↔ Function.Injective ac :=
  (reduced_none_iff h hr z).trans (run_iff_packet hr m hi)

end BMSZ.Construction.FixedAC
