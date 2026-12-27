import CombUnipotent.Construction.MarkedIndices

/-! # An executable list of the labels at one ordered signature -/

namespace BMSZ.Construction.FixedAC
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {τ : PBP} {w : PPSet}

/-- Type B uses both terminal labels before the separate determinant factor. -/
def raw (xs : DualPart) (s : Kind) : List (PBP × PPSet) :=
  if s = .B then extended xs .Bplus ++ extended xs .Bminus else extended xs (root s)

theorem nodup_raw (xs : DualPart) (s : Kind) : (raw xs s).Nodup := by
  unfold raw
  split
  · refine List.nodup_append.mpr ⟨nodup_extended _ _,nodup_extended _ _,?_⟩
    rintro ⟨a,v⟩ ha ⟨b,u⟩ hb eq
    cases eq
    exact (show RootType.Bplus ≠ .Bminus by decide)
      (((mem_extended _ _ _ _).mp ha).2.1.symm.trans ((mem_extended _ _ _ _).mp hb).2.1)
  · exact nodup_extended _ _

theorem mem_raw (hr : quaternionic s = false) :
    (τ,w) ∈ raw xs s ↔ ordinary τ.γ = s ∧ (τ,w) ∈ extended xs τ.γ := by
  rw [raw]
  split
  · next hs =>
    subst s
    rw [List.mem_append]
    constructor
    · rintro (ht|ht) <;> rw [((mem_extended _ _ _ _).mp ht).2.1] <;> exact ⟨rfl,ht⟩
    · rintro ⟨he,ht⟩
      have hh : PBP.IsB τ.γ := by
        cases ha : τ.γ <;> simp [ordinary,PBP.IsB,ha] at he ⊢
      rcases hh with ha|ha
      · exact .inl (by rwa [ha] at ht)
      · exact .inr (by rwa [ha] at ht)
  · next hn =>
    constructor
    · intro ht
      rw [((mem_extended _ _ _ _).mp ht).2.1]
      exact ⟨root_ordinary hr,ht⟩
    · rintro ⟨he,ht⟩
      have hh : τ.γ = root s := by
        subst s
        cases ha : τ.γ <;> first | rfl | rw [ha] at hn; contradiction
      rwa [hh] at ht

/-- Filter the whole ordered signature, retaining the primitive selection. -/
def fibre (xs : DualPart) (s : Kind) (z : Signs) :=
  (raw xs s).filter fun p ↦ decide (p.1.signature = z)

theorem mem_fibre (hr : quaternionic s = false) :
    (τ,w) ∈ fibre xs s z ↔
      (ordinary τ.γ = s ∧ (τ,w) ∈ extended xs τ.γ) ∧ τ.signature = z := by
  simp only [fibre,List.mem_filter,decide_eq_true_eq,mem_raw hr]

/-- The enumeration and the recursive construction have exactly the same indices. -/
def indexEquiv (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    {a // a ∈ fibre xs s z} ≃ AtKind xs s z where
  toFun p :=
    let hh := (mem_fibre hr).mp p.property
    ⟨⟨p.val.1,p.val.2,h.of_ordinary ((root_ordinary hr).trans hh.1.1.symm),hh.1.2⟩,
      hh.1.1,hh.2⟩
  invFun p := ⟨(p.val.t,p.val.w),(mem_fibre hr).mpr
    ⟨⟨p.property.1,p.val.mem⟩,p.property.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def parameterEquiv (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    {a // a ∈ fibre xs s z} ≃ ExtendedAt xs s z :=
  (indexEquiv h hr z).trans (nodeEquiv h hr z).symm

/-- Every legal determinant bit is included, with only exponent zero at empty D. -/
def labels (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    List (Labels xs s z) :=
  (fibre xs s z).attach.map (parameterEquiv h hr z) ×ˢ List.finRange (twists xs s)

theorem nodup_labels (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (z : Signs) :
    (labels h hr z).Nodup :=
  (List.Nodup.map (parameterEquiv h hr z).injective
    (((nodup_raw xs s).filter _).attach)).product (List.nodup_finRange _)

theorem mem_labels (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a : Labels xs s z) : a ∈ labels h hr z := by
  obtain ⟨a,e⟩ := a
  let f := parameterEquiv h hr z
  exact List.mem_product.mpr ⟨List.mem_map.mpr
    ⟨f.symm a,List.mem_attach _ _,f.apply_symm_apply _⟩,List.mem_finRange _⟩

/-- A list presentation with the determinant twist, before passing to the free abelian group. -/
def terms (h : OrbitInput xs (root s)) (hr : quaternionic s = false) (a : Labels xs s z) :
    ACResult :=
  let p := (nodeEquiv h hr z a.1).val
  ACResult.pre (p.t.cycle p.w) (a.2.castLE (twists_le xs s))

theorem realize_terms (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a : Labels xs s z) : (terms h hr a).realize = ordinaryCycle h hr z a := rfl

theorem terms_unit (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a : Labels xs s z) : (terms h hr a).UnitCoeffs := by
  let p := (nodeEquiv h hr z a.1).val
  exact ACResult.UnitCoeffs.pre (p.t.cycle_multiplicity p.w).1 _

theorem terms_width (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a : Labels xs s z) : (terms h hr a).Width (bvCols xs (root s)).length := by
  let p := nodeEquiv h hr z a.1
  have hh : ordinary p.val.t.γ = ordinary (root s) := p.property.1.trans (root_ordinary hr).symm
  rw [← bvCols_of_ordinary hh]
  exact (cycle_width p.val.valid p.val.mem).pre _

/-- This criterion compares the full Finsupp values, independently of term order. -/
theorem eq_iff_perm (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a b : Labels xs s z) :
    ordinaryCycle h hr z a = ordinaryCycle h hr z b ↔ (terms h hr a).Perm (terms h hr b) :=
  ACResult.realize_eq_iff_perm (terms_unit h hr a) (terms_unit h hr b)
    (terms_width h hr a) (terms_width h hr b)

end BMSZ.Construction.FixedAC
