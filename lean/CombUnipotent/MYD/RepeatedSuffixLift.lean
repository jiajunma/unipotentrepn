import CombUnipotent.MYD.RepeatedSuffixSigns

/-! # Single surviving diagrams for an arbitrary orthogonal suffix -/

namespace DualPart.RepeatedSuffix
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y n : ℕ} {b a : Bool} {τ ρ : PBP} {E : ILS}

/-- A d-ending painting with a single surviving negative truncation. -/
def Neg (dp : DualPart) (b : Bool) (E : ILS) : Prop :=
  ∃ τ ∈ bdList dp b ∅, tailClass τ = .DD ∧ (τ.cycle ∅).truncMinus = [(1,E)]

/-- A positive truncation which is the only surviving branch. -/
def Pos (dp : DualPart) (b : Bool) (E : ILS) : Prop :=
  ∃ τ ∈ bdList dp b ∅, tailClass τ = .RC ∧ (τ.cycle ∅).truncPlus = [(1,E)] ∧
    (τ.cycle ∅).truncMinus = []

theorem sign_cons (a : Bool) (z : ℤ × ℤ) (F : ILS) :
    sign a (z :: F) =
      (if a then (z.1,-z.2) else (-z.1,z.2)) :: (sign a ((0,0) :: F)).tail := by
  cases a <;> simp [sign,ILS.twistBD,List.mapIdx_cons,ILS.twistBDRow]

/-- Vary the first positive multiplicity, retaining a prescribed
determinant symmetry in the later marks. -/
structure Supply (dp : DualPart) (b a : Bool) (n : ℕ) (F : ℕ → ILS) : Prop where
  positive : 0 < n
  axis : ∀ p z, sign a (z :: F p) =
    (if a then (z.1,-z.2) else (-z.1,z.2)) :: F p
  next : ∀ p z, far (z :: F p) = z :: F (p+1)
  ordinary : ∀ p q : ℕ, p+q=n → ∃ τ ∈ bdList dp b ∅,
    (0 < p → tailClass τ = .RC) ∧ τ.cycle ∅ = [(1,sign true ((↑p,↑q) :: F p))]
  negative : 2 ≤ n → Neg dp b (((↑n : ℤ)-1,0) :: F (n-1))

def Ready (dp : DualPart) (b a : Bool) : Prop := ∃ n F, Supply dp b a n F

def Full (dp : DualPart) (b a : Bool) : Prop :=
  ∃ τ ∈ bdList dp b ∅, ∃ E, τ.cycle ∅ = [(1,E)] ∧ sign a E = E

def Active (dp : DualPart) (b a : Bool) : Prop :=
  ∃ E, Pos dp b E ∧ sign a E = E

theorem positive_cycle {p q : ℕ} {F : ILS} (hp : 0 < p) (ht : τ ∈ bdList dp b ∅)
    (hr : tailClass τ = .RC) (he : τ.cycle ∅ = [(1,sign true ((↑p,↑q) :: F))]) :
    Pos dp b (sign true (((p : ℤ)-1,↑q) :: F)) := by
  refine ⟨τ,ht,hr,?_,?_⟩
  · rw [he,sign_cons,sign_cons true ((p : ℤ)-1,↑q)]
    have hh : (1 : ℤ) ≤ p := by omega
    simp [ACResult.truncPlus,hh]
  · rw [he,sign_cons]
    simp [ACResult.truncMinus]
    omega

theorem Ready.full (h : Ready dp b a) : Full dp b a := by
  obtain ⟨n,F,h⟩ := h
  cases a
  · obtain ⟨τ,ht,_,he⟩ := h.ordinary 0 n (by omega)
    exact ⟨τ,ht,_,he,by rw [sign_comm,h.axis]; simp⟩
  · obtain ⟨τ,ht,_,he⟩ := h.ordinary n 0 (by omega)
    exact ⟨τ,ht,_,he,by rw [sign_twice,h.axis]; simp⟩

theorem Ready.active (h : Ready dp b a) : Active dp b a := by
  obtain ⟨n,F,h⟩ := h
  have hp := h.positive
  cases a
  · obtain ⟨τ,ht,hr,he⟩ := h.ordinary 1 (n-1) (by omega)
    exact ⟨_,positive_cycle Nat.one_pos ht (hr Nat.one_pos) he,by rw [sign_comm,h.axis]; simp⟩
  · obtain ⟨τ,ht,hr,he⟩ := h.ordinary n 0 (by omega)
    exact ⟨_,positive_cycle hp ht (hr hp) he,by rw [sign_twice,h.axis]; simp⟩

/-- A choice of negative and positive singleton cuts with the given relative sign. -/
def Pair (dp : DualPart) (b : Bool) (f : Phase) : Prop :=
  ∃ E, Neg dp b E ∧ Pos dp b (f.act E)

/-- At a non-repeated suffix the same negative cut supplies both final phases. -/
theorem Supply.finish {F : ℕ → ILS} (h : Supply dp b true n F) (hn : 2 ≤ n) :
    ∃ E, Neg dp b E ∧ sign true E = E ∧ Pos dp b (far E) := by
  obtain ⟨τ,ht,hr,he⟩ := h.ordinary n 0 (by omega)
  have hp := positive_cycle h.positive ht (hr h.positive) he
  refine ⟨_,h.negative hn,by rw [h.axis]; simp,?_⟩
  rw [h.next,Nat.sub_add_cancel h.positive]
  simpa [h.axis] using hp

theorem epsilon (ht : τ.HasTail) {c : TailClass} (hc : tailClass τ = c) :
    τ.epsilon = (if c = .DD then 0 else 1) := by
  have hε := ht.tailClass_d
  rw [hc] at hε
  split
  · exact hε.mp (by assumption)
  · have : τ.epsilon ≠ 0 := mt hε.mpr (by assumption)
    omega

/-- Inverse double descent with the given outer tail, using the empty selection. -/
theorem lift (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hr : ρ ∈ bdList dp b ∅) (c : TailClass) (u : Exponent)
    (hu : u ∈ (tailD ((x-y)/2+1)).get c)
    (hi : y = first dp → tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC c u)) :
    ∃ τ : PBP, BDParam (x :: y :: dp) b τ ∅ ∧ tailClass τ = c ∧
      τ.paperTailSignature = (↑u.1,↑u.2) ∧ τ.epsilon = (if c = .DD then 0 else 1) ∧
      τ.descended.descended = ρ := by
  obtain ⟨τ,⟨ht,hc,he,hd⟩,_⟩ := (prop_11_4_coordinates (ρ := ρ) h).mpr ⟨hu,hr,hi⟩
  exact ⟨τ,⟨ht,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,hc,
    by rw [← τ.tailExp_cast,he],epsilon (bd_tail h ht) hc,hd⟩

theorem balanced (h : OrbitInput (x :: y :: y :: dp) (bdLabel b))
    (hr : ρ ∈ bdList (y :: dp) b ∅) (c : TailClass) (u : Exponent)
    (hu : u ∈ (tailD ((x-y)/2+1)).get c)
    (hi : tailClass ρ = .DD ∨ (tailClass ρ = .RC ∧ HasSC c u)) :
    ∃ τ : PBP, BDParam (x :: y :: y :: dp) b τ ∅ ∧ tailClass τ = c ∧
      τ.paperTailSignature = (↑u.1,↑u.2) ∧ τ.epsilon = (if c = .DD then 0 else 1) ∧
      (τ.cycle ∅).Perm (τ.plusCycle (ρ.cycle ∅) ++ τ.minusCycle (ρ.cycle ∅)) := by
  obtain ⟨τ,t,hc,he,hε,hd⟩ := lift h hr c u hu (fun _ ↦ hi)
  have hs := (t.split h τ.isDescent_descended τ.descended.isDescent_descended).1
  rw [hd, show PPSet.descendCM ∅ = ∅ by ext; simp [PPSet.mem_descendCM]] at hs
  exact ⟨τ,t,hc,he,hε,hs⟩

def body (k d : ℤ) (E : ILS) (p : ℕ) : ILS := (k,k) :: rot (p-d) E

/-- A two-step lift with a single input channel. Here d is the size of
the new tail and s is 0 in the ordinary case and 1 for a balanced pair. -/
theorem supply_of_lifts {k : ℤ} {d s : ℕ}
    (hn : 0 < n) (hs : n+s = 2*d) (ha : sign (!a) E = E)
    (h : ∀ (c : TailClass) (p q : ℕ), p+q=n → Range c (p,q) →
      ∃ τ ∈ bdList dp b ∅, tailClass τ = c ∧
        τ.cycle ∅ = [(1,if c = .DD then ((↑p,↑q) :: body k d E p)
          else sign true ((↑p,↑q) :: body k d E p))]) :
    Supply dp b a n (body k d E) where
  positive := hn
  axis p z := by simp only [body,shift,rot_sign,ha]
  next p z := by
    simp only [body,far_shift]
    rw [show ((↑(p+1 : ℕ) : ℤ)-d) = (↑p-d)+1 by omega,rot_add]
  ordinary p q he := by
    let c : TailClass := if p = 0 then .SS else .RC
    have h₀ : Range c (p,q) := by unfold c; split <;> simp [Range] <;> omega
    obtain ⟨τ,ht,hc,hcy⟩ := h c p q he h₀
    have h₁ : c ≠ .DD := by unfold c; split <;> decide
    exact ⟨τ,ht,fun hp ↦ by simp [hc,c,hp.ne'],by rwa [ite_eq_right h₁] at hcy⟩
  negative h₂ := by
    obtain ⟨τ,ht,hc,hcy⟩ := h .DD (n-1) 1 (by omega) (by simp [Range]; omega)
    exact ⟨τ,ht,hc,by simp [hcy,ACResult.truncMinus,Nat.cast_sub hn]⟩

theorem single_family {k : ℤ} {d s p q : ℕ} {c : TailClass}
    (hs : p+q+s = 2*d)
    (ht : τ.paperTailSignature = (↑p,↑(q+s)))
    (he : τ.epsilon = (if c = .DD then 0 else 1)) :
    (ACResult.intermediate [(1,E)] τ k).family p q τ.epsilon =
      [(1,if c = .DD then ((↑p,↑q) :: body k d E p)
          else sign true ((↑p,↑q) :: body k d E p))] := by
  have hj : τ.paperGammaTau = (p : ℤ) - d := by
    simp only [PBP.paperGammaTau,ht]
    omega
  simp only [ACResult.intermediate,List.map_cons,List.map_nil,ILS.augment,rot_cons,hj]
  by_cases hc : c = .DD <;>
    simp [ACResult.family,ACResult.augment,ILS.augment,ACResult.twistBD,sign,body,he,hc]

theorem supply_balanced (h : OrbitInput (x :: y :: y :: dp) (bdLabel b))
    (hA : Active (y :: dp) b (!a)) :
    ∃ F, Supply (x :: y :: y :: dp) b a (2*((x-y)/2)+1) F := by
  obtain ⟨E,⟨ρ,hr,hc,hp,hm⟩,ha⟩ := hA
  let d := (x-y)/2+1
  refine ⟨_,supply_of_lifts (d := d) (k := 0) (s := 1) (by omega) (by omega) ha ?_⟩
  intro c p q he hu
  have hu' : (p,q+1) ∈ (tailD d).get c := by
    rw [mem_tailD]
    cases c <;> simp [Range] at hu ⊢ <;> omega
  have hs : HasSC c (p,q+1) := by
    cases c <;> simp [HasSC, Range] at hu ⊢
    omega
  obtain ⟨τ,t,ht,hw,hε,hcy⟩ := balanced h hr c (p,q+1) hu' (.inr ⟨hc,hs⟩)
  have hnil : τ.minusCycle (ρ.cycle ∅) = [] := by
    simp [PBP.minusCycle,hm,ACResult.family,ACResult.intermediate,ACResult.augment,ACResult.twistBD]
  rw [hnil,List.append_nil,PBP.plusCycle,hp,hw] at hcy
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hcy
  rw [single_family (d := d) (s := 1) (by omega) hw hε,List.perm_singleton] at hcy
  exact ⟨τ,t.paint,ht,hcy⟩


theorem supply_plain (h : OrbitInput (x :: y :: dp) (bdLabel b)) (hg : y ≠ first dp)
    (hn : orbitDim (y :: dp) (bdLabel b).dualDescent ≠ oddDimension (bdLabel b).dualDescent)
    (hF : Full dp b (!a)) :
    ∃ F, Supply (x :: y :: dp) b a (2*((x-y)/2+1)) F := by
  obtain ⟨ρ,hr,E,hc,ha⟩ := hF
  let d := (x-y)/2+1
  let k := standardParameter (y :: dp) (bdLabel b).dualDescent
  refine ⟨_,supply_of_lifts (d := d) (k := k) (s := 0) (by omega) rfl ha ?_⟩
  intro c p q he hu
  obtain ⟨τ,t,ht,hw,hε,hd⟩ := lift h hr c (p,q)
    ((mem_tailD _ _ _).mpr ⟨he,hu⟩) (fun h' ↦ (hg h').elim)
  have u := τ.isDescent_descended
  obtain ⟨hi,hv⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  have hh := bd_tail h t.paint
  have hy : τ.descended.depth ≠ 0 := by rw [Ne,depth_iff hi hv,bd_mid_type t h u]; exact hn
  have hcy := lemma_11_5_a hi hv hh u τ.descended.isDescent_descended (bd_nonzero h t) hy hg
  rw [PPSet.descend_orthogonal t.orthogonal,PPSet.descend_symplectic (hh.middle u).1,
      bd_mid_type t h u,hd,show PPSet.descendCM ∅ = ∅ by ext; simp [PPSet.mem_descendCM],
      hc,PBP.standardCycle,show PPSet.epsilon ∅ = 0 by simp [PPSet.epsilon],ACResult.pre_zero,hw]
    at hcy
  exact ⟨τ,t.paint,ht,hcy.trans (single_family (s := 0) (d := d) (by omega) hw hε)⟩

theorem supply_column (h : OrbitInput dp (bdLabel b)) (hc : (bvDiagram h).rowLen 0 = 1)
    (hn : (bvDiagram h).card = n) (hp : 0 < n) : Supply dp b a n (fun _ ↦ []) := by
  have get (p q : ℤ) (hh : p.natAbs + q.natAbs = n) :
      ∃ τ : PBP, BDParam dp b τ ∅ ∧ ∃ e, bdEntry τ e = (p,q) := by
    have hm : (p,q) ∈ SignTargetSet (bvDiagram h).card :=
      (mem_SignTargetSet _ _ _).mpr (hh.trans hn.symm)
    obtain ⟨⟨⟨⟨τ,w⟩,t⟩,e⟩,he⟩ := (lemma_11_1_b h hc).2 ⟨_,hm⟩
    change BDParam dp b τ w at t
    obtain ⟨_,_,rfl⟩ := t.column_base h hc
    have hz := congrArg Subtype.val he
    exact ⟨τ,t,e,by simpa only [signedFirstBD,bdFirstMark_eq h hc] using hz⟩
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro p z
    cases a <;> simp [sign,ILS.twistBD,List.mapIdx_cons,ILS.twistBDRow]
  · intro p z; rfl
  · intro p q he
    obtain ⟨τ,t,e,hz⟩ := get p (-q) (by omega)
    obtain ⟨ht,hu,_⟩ := t.column_base h hc
    have hh := PBP.single_weights τ.isDescent_descended hu ht
    have hd : τ.epsilon = 0 → 1 ≤ τ.paperTailSignature.1 := fun hh ↦
      (PBP.paperTail_bounds ht ((PBP.epsilon_zero_iff_paperTailSymbol_d ht).mp hh)).1
    have hs : e = 0 ∧ τ.epsilon = 1 ∧ τ.signature.1 = p := by
      simp only [bdEntry,lemma_11_1_signed_first_entry] at hz
      split_ifs at hz <;> simp only [Prod.mk.injEq] at hz <;> omega
    refine ⟨τ,t.paint,?_,?_⟩
    · intro hpos
      have hx := ht.tailClass_d
      have hy := ht.tailClass_s
      have hk := τ.tailExp_cast
      rw [Prod.mk.injEq] at hk
      cases hf : tailClass τ <;> simp [hf] at hx hy ⊢ <;> omega
    · have hcy := t.column_cycle h hc e
      rw [hz,hs.1,ACResult.pre_zero] at hcy
      simpa [sign,ILS.twistBD,List.mapIdx_cons,ILS.twistBDRow] using hcy
  · intro h₂
    obtain ⟨τ,t,e,hz⟩ := get (n-1 : ℤ) 1 (by omega)
    have hs : e = 0 ∧ τ.epsilon = 0 := by
      simp only [bdEntry,lemma_11_1_signed_first_entry] at hz
      split_ifs at hz <;> simp only [Prod.mk.injEq] at hz <;> omega
    have hcy := t.column_cycle h hc e
    rw [hz,hs.1,ACResult.pre_zero] at hcy
    exact ⟨τ,t.paint,(t.column_base h hc).1.tailClass_d.mpr hs.2,by rw [hcy]; rfl⟩

end DualPart.RepeatedSuffix
