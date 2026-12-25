import CombUnipotent.CountingProof.OrthogonalBase

/-! # The candidate pairs in Proposition 11.4 and their signatures -/

namespace SignatureCounts
open BMSZ.Orbit

/-- Tail exponents and the twice-descended painting. -/
def record (τ : PBP) : Exponent × PBP := (τ.tailExp,τ.descended.descended)

/-- The list on the right of (11.6), restricted by (11.8) at a tie.
The tail class is fixed, so the two exponents recover the whole tail. -/
def candidates (k : ℕ) (strict : Bool) (l : List PBP) (c : TailClass) : List (Exponent × PBP) :=
  if strict then (tailD k).get c ×ˢ l else
    (tailD k).get c ×ˢ part l .DD ++ (blocked k).get c ×ˢ part l .RC

def combined (z : ℕ) (a : Exponent × PBP) : Exponent :=
  (z+a.1.1+a.2.signature.1,z+a.1.2+a.2.signature.2)

theorem mem_candidates {k : ℕ} {strict : Bool} {l : List PBP} {c : TailClass} {u : Exponent}
    {ρ : PBP} (hk : 0 < k) :
    (u,ρ) ∈ candidates k strict l c ↔ u ∈ (tailD k).get c ∧ ρ ∈ l ∧
      (strict = false → tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC c u)) := by
  cases strict <;> simp [candidates,List.mem_product,mem_part,mem_blocked c u hk]; tauto

theorem product_signatures (z : ℕ) (l : Terms) (r : List PBP) :
    (l ×ˢ r).map (combined z) = product z l (r.map PBP.signature) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.product_cons,List.map_append,ih]
    simp only [product,List.flatMap_cons,shift,List.map_map,Function.comp_def,combined]

theorem product_perm {l r : Terms} (h : l.Perm r) (z : ℕ) (t : Terms) :
    (product z t l).Perm (product z t r) := by
  exact List.Perm.flatMap_left t fun u _ ↦ h.map _

theorem Recovers.candidates (k z : ℕ) (strict : Bool) {l : List PBP} {f : Triple}
    (h : Recovers l f) (c : TailClass) :
    ((candidates k strict l c).map (combined z)).Perm ((step k z strict f).get c) := by
  rw [step_get,SignatureCounts.candidates]
  split
  · rw [product_signatures]
    exact product_perm h.all _ _
  · rw [List.map_append,product_signatures,product_signatures]
    exact (product_perm (h .DD) _ _).append (product_perm (h .RC) _ _)

end SignatureCounts

namespace DualPart
open BMSZ.Orbit SignatureCounts
variable {dp : DualPart} {x y : ℕ} {b : Bool} {τ υ ρ : PBP} {c : TailClass}

theorem recurse_pair (x y : ℕ) (dp : DualPart) (b : Bool) :
    recurse b (x :: y :: dp) =
      step ((x-y)/2+1) (y-1) (decide (first dp < y)) (recurse b dp) := by
  cases dp <;> rfl

/-- The tail length and the two exponents of the common monomial
in Proposition 10.11. -/
theorem bd_step_numbers (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (ht : τ ∈ bdList (x :: y :: dp) b ∅) (u : τ.IsDescent υ) (v : υ.IsDescent ρ) :
    τ.paperTailSymbols.length = (x-y)/2+1 ∧ τ.signature = combined (y-1) (τ.tailExp,ρ) := by
  obtain ⟨he,hs⟩ := mem_bdSpecial.mp ht
  have hr₁ : row (x :: y :: dp) 1 = x := by rw [row,h.regular]; rfl
  have hr₂ : row (x :: y :: dp) 2 = y := by rw [row,h.regular]; rfl
  have hle := h.head_ge
  have hx := h.head_mod
  have hy := h.tail.head_mod
  have hp := h.tail.head_pos
  rcases bd_cases he with ⟨rfl,hb⟩|⟨rfl,hd⟩
  · have hsig := PBP.twoStep_signature_B hb u v (hs.height_B hb)
    obtain ⟨ha,hb'⟩ := special_first_B (x :: y :: dp) hb
    rw [hr₂] at ha
    rw [hr₁] at hb'
    rw [← τ.tailExp_cast,hs.shapes_eq.1,ha,Prod.mk.injEq] at hsig
    rw [τ.paperTailSymbols_length_B hb,PBP.tailLen_B,hs.shapes_eq.1,hs.shapes_eq.2,ha,hb']
    simp only [bdLabel,↓reduceIte,RootType.dualDescent,oddRows,Bool.toNat_false,
      Prod.fst_add,Prod.snd_add,combined,Prod.ext_iff] at hx hy hsig ⊢
    omega
  · have hsig := PBP.twoStep_signature_D hd u v
    obtain ⟨ha,hb'⟩ := special_first_D (x :: y :: dp)
    rw [hr₁] at ha
    rw [hr₂] at hb'
    rw [← τ.tailExp_cast,hs.shapes_eq.2,hd,hb',Prod.mk.injEq] at hsig
    rw [τ.paperTailSymbols_length_D hd,PBP.tailLen_D,hs.shapes_eq.1,hs.shapes_eq.2,hd,ha,hb']
    simp only [bdLabel,reduceCtorEq,↓reduceIte,RootType.dualDescent,oddRows,Bool.toNat_true,
      Prod.fst_add,Prod.snd_add,combined,Prod.ext_iff] at hx hy hsig ⊢
    omega

theorem bd_step_member (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (ht : τ ∈ part (bdList (x :: y :: dp) b ∅) c) :
    record τ ∈ candidates ((x-y)/2+1) (decide (first dp < y)) (bdList dp b ∅) c := by
  obtain ⟨hm,rfl⟩ := mem_part.mp ht
  have hh := bd_tail h hm
  have u := τ.isDescent_descended
  have v := τ.descended.isDescent_descended
  have hi := hh.mem_tail
  rw [(bd_step_numbers h hm u v).1] at hi
  refine (mem_candidates (Nat.succ_pos _)).mpr ⟨hi,bd_double h hm u v,?_⟩
  intro hs
  have htie : y = first dp := by
    have hle : first dp ≤ y := by
      cases dp with
      | nil => exact Nat.zero_le _
      | cons z zs => exact h.tail.head_ge
    simp at hs
    omega
  obtain ⟨he,ht'⟩ := mem_bdSpecial.mp hm
  obtain ⟨hυ,hu⟩ := descent_input (h.of_ordinary he.symm) ht'.extended_empty u
  obtain ⟨z,hz⟩ := (cm_tail hυ hu (hh.middle u).1 v htie).1.symbol
  have him := prop_11_4_image hυ hu hh u v htie hz
  rw [hh.hasSC]
  rcases him with rfl|⟨(rfl|rfl),ha⟩ <;> simp [tailClass,hz] <;> exact ha

theorem bd_step_subperm (h : OrbitInput (x :: y :: dp) (bdLabel b)) (c : TailClass) :
    ((part (bdList (x :: y :: dp) b ∅) c).map record).Subperm
      (candidates ((x-y)/2+1) (decide (first dp < y)) (bdList dp b ∅) c) := by
  apply List.Nodup.subperm
  · refine (nodup_part (nodup_bdList _ _ _)).map_on ?_
    intro τ ht σ hs he
    obtain ⟨ht',hc⟩ := mem_part.mp ht
    obtain ⟨hs',hc'⟩ := mem_part.mp hs
    obtain ⟨a,ha⟩ := mem_bdSpecial.mp ht'
    obtain ⟨d,hd⟩ := mem_bdSpecial.mp hs'
    simp only [record,Prod.mk.injEq] at he
    obtain ⟨he₁,he₂⟩ := he
    exact prop_11_4_injective ha hd (bd_orthogonal a) (a.trans d.symm) τ.isDescent_descended
      τ.descended.isDescent_descended σ.isDescent_descended
      (by rw [he₂]; exact σ.descended.isDescent_descended)
      ((bd_tail h ht').perm_of_class (bd_tail h hs') (hc.trans hc'.symm) he₁)
  · intro r hr
    obtain ⟨τ,ht,rfl⟩ := List.mem_map.mp hr
    exact bd_step_member h ht

end DualPart
