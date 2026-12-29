import CombUnipotent.Cartans.PacketSourceLeft
import CombUnipotent.Cartans.PacketSourceJ

/-! # The left representation in the first formula of Counting, Proposition 3.33 -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit


open Module Representation Wall Finset Wreath SignedPerm OAI.Saxl

section Subquotient

variable {G I K V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {b : Basis I ℂ V}
  {c : Basis K ℂ W} {e : K ↪ I} {i : I}

def expand (b : Basis I ℂ V) (c : Basis K ℂ W) (e : K ↪ I) : W →ₗ[ℂ] V :=
  c.constr ℂ fun k ↦ b (e k)

theorem expand_on (k : K) : expand b c e (c k) = b (e k) := by
  rw [expand,c.constr_basis]

/-- Entries outside the cell but in its generated span cannot re-enter the cell. -/
theorem no_back (h : Set.range e = cell ρ b i) (g : G)
    {j : I} (hj : reach ρ b i j) (ho : j ∉ Set.range e) :
    extract b c e (ρ g (b j)) = 0 := by
  apply c.ext_elem
  intro k
  rw [extract_coord,map_zero]
  have hk : e k ∈ cell ρ b i := h ▸ Set.mem_range_self _
  by_contra hn
  apply ho
  rw [h]
  exact ⟨hj, Relation.ReflTransGen.trans (.single ⟨g,hn⟩) hk.2⟩

theorem pass (h : Set.range e = cell ρ b i) (g : G) (x : V)
    (hx : x ∈ basal b {j | reach ρ b i j}) :
    extract b c e (ρ g x) = extract b c e (ρ g (expand b c e (extract b c e x))) := by
  change x ∈ Submodule.span ℂ (b '' {j | reach ρ b i j}) at hx
  induction hx using Submodule.span_induction with
  | mem _ hj =>
    obtain ⟨j,hj,rfl⟩ := hj
    by_cases ho : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := ho
      rw [extract_on,expand_on]
    · rw [extract_off e ho,map_zero,map_zero,map_zero,no_back h g hj ho]
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add,← ha,← hb]
  | smul _ _ _ ha => simp only [map_smul,← ha]

/-- The usual cell subquotient in the coordinates of any basis indexed by its cell. -/
def restrictedCell (c : Basis K ℂ W) (h : Set.range e = cell ρ b i) : Representation ℂ G W where
  toFun g := extract b c e ∘ₗ ρ g ∘ₗ expand b c e
  map_one' := by
    apply c.ext
    intro k
    rw [LinearMap.comp_apply,LinearMap.comp_apply,expand_on,map_one]
    exact extract_on e k
  map_mul' g s := by
    apply c.ext
    intro k
    change extract b c e (ρ (g * s) (expand b c e (c k))) =
      extract b c e (ρ g (expand b c e (extract b c e (ρ s (expand b c e (c k))))))
    have hk : e k ∈ cell ρ b i := h ▸ Set.mem_range_self _
    rw [expand_on,map_mul]
    exact pass h g _ (generated i s _ (basic b hk.1))

theorem trace_cell [Fintype K] [FiniteDimensional ℂ W] (h : Set.range e = cell ρ b i) (g : G) :
    (restrictedCell c h).character g = ∑ k, b.repr (ρ g (b (e k))) (e k) := by
  rw [trace_on_basis _ c]
  refine sum_congr rfl fun k _ ↦ ?_
  change c.repr (extract b c e (ρ g (expand b c e (c k)))) k = _
  rw [expand_on,extract_coord]

end Subquotient

variable {P : Packet} {D : P.Rows} {E : D.RegularInput}
  {B : Out E} {M : B.Maximal} {A : Geometry M}

abbrev Live (M : B.Maximal) := {i : D.highest.K M.t.1 // lives E ⟨M.t.1,i⟩}

def liveEmbedding (M : B.Maximal) : Live M ↪ Vertex D where
  toFun i := ⟨M.t.1,i.val⟩
  inj' _ _ h := Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)

namespace Into

variable (I : Into A) (C : Cells D)

include I C in
theorem range_live :
    Set.range (liveEmbedding M) = cell (leftAction D) D.highest.c M.t := by
  ext k
  rw [I.left_iff C]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,i.prop⟩
  · obtain ⟨z,i⟩ := k
    rintro ⟨he,hi⟩
    change z = M.t.1 at he
    subst z
    exact ⟨⟨i,hi⟩,rfl⟩

include I in
/-- Lemma 3.35 with the defining first-occurrence property of
j-induction in the same reflection space on the right. -/
theorem lemma_3_35_j (hh : A.Hotta C) (polydata : C.Polynomial)
    {k : Vertex D} (hk : lives E k) :
    (E.Y k).ann = (E.Y M.t).ann ↔
      ∃ d, IsJ P.φ (ambient P) (line P) (P.res.action (C.sign (headLabel D k.1))) d := by
  rw [I.maximal_iff_label C hk]
  have h := A.prop_3_33_j C hh polydata
  constructor
  · intro he
    rw [he]
    exact ⟨_,h⟩
  · rintro ⟨d,hj⟩
    have hd : d = C.fake (C.sign (headLabel D M.t.1)) :=
      hj.source_first.least.unique h.source_first.least
    subst d
    obtain ⟨e⟩ := hj.unique h.target_simple
      (Nat.pos_of_ne_zero (h.copies.trans_ne one_ne_zero))
      (h.target_first.at_degree.trans_ne one_ne_zero)
    exact C.twice_sign.injective (distinct_index P.res (char_iso e))

def left : Representation ℂ D.highest.H (Live M → ℂ) :=
  restrictedCell (Pi.basisFun ℂ (Live M)) (I.range_live C)

end Into

def diagonal (D : P.Rows) (z : D.highest.C) (i : D.highest.K z) (h : D.highest.H)
    (s : P.H) : ℂ :=
  (D.highest.d z).repr (realize (D.highest.Q z) (h,P.φ s) (D.highest.d z i)) i

namespace Geometry

variable (A : Geometry M)

include A in
theorem negative {z : D.highest.C} {i : D.highest.K z} (hi : ¬ lives E ⟨z,i⟩) :
    ∃ t : P.H, block D z (P.φ t) (D.highest.d z i) = - D.highest.d z i := by
  obtain ⟨j,⟨t,ht⟩,hj⟩ := E.descent _ (not_nontrivial_iff_subsingleton.mp hi)
  refine ⟨t,?_⟩
  apply (D.highest.d z).ext_elem
  intro k
  rw [ht]
  change (D.highest.d z).repr (realize (D.highest.Q z) (1,P.simple j) (D.highest.d z i)) k = _
  rw [← block_entry D z i]
  change D.highest.c.repr (rightAction D _ (D.highest.c _)) _ = _
  rw [A.vanish j _ hj]
  by_cases he : i = k
  · subst k
    simp
  have hne : (⟨z,i⟩ : Vertex D) ≠ ⟨z,k⟩ :=
    fun h ↦ he (eq_of_heq (Sigma.mk.inj h).2)
  simp [Finsupp.single_apply,he,hne]

include A in
theorem dead {z : D.highest.C} {i : D.highest.K z} (hi : ¬ lives E ⟨z,i⟩)
    (h : D.highest.H) : mean (diagonal D z i h) = 0 := by
  obtain ⟨t,ht⟩ := A.negative hi
  have he : mean (diagonal D z i h) = mean (fun s ↦ (-1 : ℂ) * diagonal D z i h s) := by
    refine mean_equiv (Equiv.mulRight t) (fun s ↦ ?_)
    have hr : (h,P.φ (s*t)) = (h,P.φ s) * (1,P.φ t) := by simp
    change diagonal D z i h s = -1 * diagonal D z i h (s*t)
    rw [diagonal,diagonal,hr,map_mul]
    change _ = -1 * (D.highest.d z).repr
      (realize (D.highest.Q z) (h,P.φ s) (block D z (P.φ t) (D.highest.d z i))) i
    rw [ht,map_neg,map_neg,Finsupp.neg_apply,neg_one_mul,neg_neg]
  rw [mean_mul,neg_one_mul] at he
  exact (CharZero.eq_neg_self_iff.mp he)

end Geometry

namespace Into

variable (I : Into A) (C : Cells D)

include I C in
theorem live {z : D.highest.C} {i : D.highest.K z} (hi : lives E ⟨z,i⟩)
    (h : D.highest.H) :
    mean (diagonal D z i h) = D.highest.c.repr (leftAction D h (D.highest.c ⟨z,i⟩)) ⟨z,i⟩ := by
  change _ = D.highest.c.repr (realize D.highest.Y (h,1) _) _
  rw [block_entry D z i]
  refine (congrArg mean (funext fun s ↦ ?_)).trans (mean_const _)
  have hr : (h,P.φ s) = (1,P.φ s) * (h,1) := by simp
  rw [diagonal,hr,map_mul]
  exact I.coord C hi s _

/-- Taking right invariants of the double cell yields the actual left
cell character. In the trace the dead columns vanish by anti-invariance,
while the coordinates of surviving columns are fixed. -/
theorem left_trace (h : D.highest.H) :
    (I.left C).character h =
      mean (fun s ↦ (realize (D.highest.Q M.t.1)).character (h,P.φ s)) := by
  rw [left,trace_cell]
  simp_rw [trace_on_basis _ (D.highest.d M.t.1)]
  change _ = mean (fun s ↦ ∑ i, diagonal D M.t.1 i h s)
  rw [mean_sum,← Fintype.sum_subtype_add_sum_subtype
    (fun i ↦ lives E ⟨M.t.1,i⟩) (fun i ↦ mean (diagonal D M.t.1 i h))]
  rw [sum_eq_zero (s := univ) (f := fun i : {i // ¬ lives E ⟨M.t.1,i⟩} ↦
    mean (diagonal D M.t.1 i.val h)) (fun i _ ↦ A.dead i.prop h),add_zero]
  exact sum_congr rfl fun i _ ↦ (I.live C i.prop h).symm

end Into

/-- The classical double cell decomposition (3.22c), only for the specified
double cell. It is stated before restricting to the stabilizer. -/
def decomposition (D : P.Rows) (ι : P.G →* D.highest.H) (z : D.highest.C) : Prop :=
  ∀ h g, (realize (D.highest.Q z)).character (h,g) =
    ∑ l, (ind ι (P.res.action l)).character h *
      (if P.family l = P.family (headLabel D z) then (P.res.action l).character g else 0)

theorem averaged (D : P.Rows) (z : D.highest.C) (l : P.L) :
    mean (fun s ↦ if P.family l = P.family (headLabel D z) then
        (P.res.action l).character (P.φ s) else 0) =
      if P.family l = P.family (headLabel D z) then (weight P.res P.φ l : ℂ) else 0 := by
  by_cases he : P.family l = P.family (headLabel D z)
  · simp [he,Continuation.weight,mean_mult]
  · simp [he,mean_const]

namespace Into

variable (I : Into A) (C : Cells D) (ι : P.G →* D.highest.H)
  (hι : decomposition D ι M.t.1)

include hι in
/-- The weighted character formula, independently of the symbol degree and
the geometric cutoff. -/
theorem weighted (h : D.highest.H) :
    (I.left C).character h = ∑ l, (ind ι (P.res.action l)).character h *
      (if P.family l = family D M.t then (weight P.res P.φ l : ℂ) else 0) := by
  rw [I.left_trace C]
  simp_rw [hι _ _,mean_sum,mean_mul,averaged D]
  rfl

include hι in
/-- The first assertion of Proposition 3.33 in the packets under consideration. -/
theorem prop_3_33_left (hh : A.Hotta C) (h : D.highest.H) :
    (I.left C).character h =
      ∑ l with Active P.res P.allowed P.φ l, (ind ι (P.res.action l)).character h := by
  rw [I.weighted C ι hι,sum_filter]
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases hw : weight P.res P.φ l = 0
  · simp [hw,Active]
  rw [← A.top_iff C hh l hw]
  by_cases ha : P.allowed l
  · let T := P.coordinates.catalogue P.res P.orbit P.i
    have cut : T.Cutoff P.allowed := A.geometricCut C hh
    have ho := (T.active_code cut (l := l) ⟨ha,hw⟩).2
    simp [Active,ha,ho]
  · simp [Active,ha]

end Into

end BMSZ.Theory.Packet.Source
