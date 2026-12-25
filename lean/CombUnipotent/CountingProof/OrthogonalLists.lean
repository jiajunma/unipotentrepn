import CombUnipotent.MYD.TailExponents

/-! # The three lists of orthogonal paintings used in Proposition 10.11 -/

namespace SignatureCounts

variable {l : List PBP} {c : TailClass} {τ : PBP}

def part (l : List PBP) (c : TailClass) := l.filter fun τ ↦ tailClass τ = c

theorem mem_part : τ ∈ part l c ↔ τ ∈ l ∧ tailClass τ = c := by
  simp [part]

theorem nodup_part (hl : l.Nodup) : (part l c).Nodup := hl.filter _

theorem part_terms (l : List PBP) (c : TailClass) :
    (part l c).map PBP.signature = (classify l).get c := (classify_get _ _).symm

theorem all_terms (l : List PBP) : (l.map PBP.signature).Perm (classify l).all :=
  List.perm_iff_count.mpr fun u ↦ (coeff_classify l u).symm

/-- Equality of the three signature polynomials, with multiplicities. -/
def Recovers (l : List PBP) (f : Triple) : Prop :=
  ∀ c, ((part l c).map PBP.signature).Perm (f.get c)

variable {f : Triple}

theorem Recovers.all (h : Recovers l f) : (l.map PBP.signature).Perm f.all := by
  have ht (c) := h c
  simp only [part_terms] at ht
  exact (all_terms l).trans (((ht .DD).append (ht .RC)).append (ht .SS))

theorem length_sum (l : List PBP) :
    (part l .DD).length + (part l .RC).length + (part l .SS).length = l.length := by
  have h := (all_terms l).length_eq
  simp only [Triple.all,List.length_append,List.length_map] at h
  have h' (c) : (part l c).length = ((classify l).get c).length := by
    rw [← part_terms,List.length_map]
  rw [h',h',h']
  exact h.symm

theorem all_lengths {α : Type*} {t : TailClass → List α}
    (hle : ∀ c, (part l c).length ≤ (t c).length)
    (htot : l.length = f.all.length) (ht : ∀ c, (t c).length = (f.get c).length) :
    ∀ c, (t c).length ≤ (part l c).length := by
  have h := length_sum l
  rw [htot,Triple.all,List.length_append,List.length_append] at h
  have hd := hle .DD
  have hr := hle .RC
  have hs := hle .SS
  have hd' : (t .DD).length = f.d.length := ht _
  have hr' : (t .RC).length = f.cr.length := ht _
  have hs' : (t .SS).length = f.s.length := ht _
  intro c
  cases c <;> omega

/-- Equal total sizes turn three disjoint injections into three bijections. -/
theorem perm_parts {α : Type*} {t : TailClass → List α} {g : PBP → α}
    (hsub : ∀ c, ((part l c).map g).Subperm (t c))
    (htot : l.length = f.all.length) (ht : ∀ c, (t c).length = (f.get c).length) :
    ∀ c, ((part l c).map g).Perm (t c) := by
  have hle (c) : (part l c).length ≤ (t c).length := by
    simpa only [List.length_map] using (hsub c).length_le
  intro c
  exact (hsub c).perm_of_length_le (by rw [List.length_map]; exact all_lengths hle htot ht c)

end SignatureCounts

namespace DualPart
open BMSZ.Orbit SignatureCounts
variable {dp : DualPart} {b : Bool} {τ σ υ ρ : PBP} {γ δ : RootType} {x y : ℕ}

def bdLabel (b : Bool) : RootType := if b then .Bplus else .D

def bdList (dp : DualPart) (b : Bool) (wp : PPSet) :=
  if b then atSelection dp .Bplus wp ++ atSelection dp .Bminus wp else atSelection dp .D wp

theorem byTail_eq (dp : DualPart) (b : Bool) (wp : PPSet) :
    byTail dp b wp = classify (bdList dp b wp) := by cases b <;> rfl

theorem nodup_bdList (dp : DualPart) (b : Bool) (wp : PPSet) : (bdList dp b wp).Nodup := by
  cases b
  · exact nodup_atSelection _ _ _
  apply (nodup_atSelection dp .Bplus wp).append (nodup_atSelection _ _ _)
  intro τ ht hs
  have := ((mem_atSelection _ _ _ _).mp ht).1.symm.trans ((mem_atSelection _ _ _ _).mp hs).1
  contradiction

theorem mem_bdList {wp : PPSet} :
    τ ∈ bdList dp b wp ↔ ordinary τ.γ = ordinary (bdLabel b) ∧ τ ∈ atSelection dp τ.γ wp := by
  cases b <;> cases h : τ.γ <;> simp [bdList,bdLabel,ordinary,mem_atSelection,h]

theorem mem_bdSpecial : τ ∈ bdList dp b ∅ ↔ ordinary τ.γ = ordinary (bdLabel b) ∧ Special dp τ :=
  mem_bdList

theorem OrbitInput.of_ordinary (h : OrbitInput dp γ) (he : ordinary γ = ordinary δ) :
    OrbitInput dp δ := by
  refine ⟨h.sorted,h.positive,?_,?_,?_⟩
  · have ho : oddRows γ = oddRows δ := by
      cases γ <;> cases δ <;> first | rfl | simp [ordinary] at he
    intro r hr hp
    rw [← ho]; exact h.parity r hr hp
  · rintro rfl; apply h.length_C; cases γ <;> simp_all [ordinary]
  · rintro rfl; apply h.length_D; cases γ <;> simp_all [ordinary]

theorem bd_cases (he : ordinary γ = ordinary (bdLabel b)) :
    (b = true ∧ PBP.IsB γ) ∨ (b = false ∧ γ = .D) := by
  cases b <;> cases γ <;> simp_all [bdLabel,ordinary,PBP.IsB]

theorem bd_orthogonal (he : ordinary γ = ordinary (bdLabel b)) : PBP.IsB γ ∨ γ = .D :=
  (bd_cases he).imp And.right And.right

theorem bd_total (h : OrbitInput dp (bdLabel b)) :
    (bdList dp b ∅).length = (recurse b dp).all.length := by
  cases b
  · have ho (x) (hx : x ∈ dp) : Odd x := Nat.odd_iff.mpr (h.row_mod x hx)
    simpa only [reduceCtorEq,bdList,↓reduceIte,evaluate_one,signatureTerms,List.length_map] using recurse_D_total dp h.sorted ho
  · have he (x) (hx : x ∈ dp) : Even x := Nat.even_iff.mpr (h.row_mod x hx)
    simpa only [bdList,↓reduceIte,evaluate_one,termsB,signatureTerms,List.length_map,List.length_append] using
      recurse_B_total dp h.sorted he h.positive

theorem bd_tail (h : OrbitInput (x :: dp) (bdLabel b)) (ht : τ ∈ bdList (x :: dp) b ∅) :
    τ.HasTail := by
  obtain ⟨he,hs⟩ := mem_bdSpecial.mp ht
  exact orthogonal_tail (h.of_ordinary he.symm) hs.extended_empty (bd_orthogonal he)

theorem bd_rest (h : OrbitInput (x :: y :: dp) (bdLabel b)) : OrbitInput dp (bdLabel b) := by
  cases b <;> exact h.tail.tail

theorem bd_double (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (ht : τ ∈ bdList (x :: y :: dp) b ∅) (u : τ.IsDescent υ) (v : υ.IsDescent ρ) :
    ρ ∈ bdList dp b ∅ := by
  obtain ⟨he,hs⟩ := mem_bdSpecial.mp ht
  have hτ := h.of_ordinary he.symm
  refine mem_bdSpecial.mpr ⟨?_,(hs.descend hτ u).descend
    (descent_input hτ hs.extended_empty u).1 v⟩
  rcases bd_cases he with ⟨rfl,hb⟩|⟨rfl,hd⟩
  · rcases (PBP.twoShapesB hb u v).2.1 with hρ|hρ <;> rw [hρ] <;> rfl
  · rw [(PBP.twoShapes hd u v).2.1]; rfl

end DualPart
