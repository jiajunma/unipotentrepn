import CombUnipotent.Cartans.PacketSource
import CombUnipotent.JInduction.Definition
import CombUnipotent.Continuation.RetainedWeight

/-! # Both inductions at the maximal primitive ideal in Counting Proposition 3.33 -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit

open Module Representation Wall Finset Wreath SignedPerm OAI.Saxl

variable {P : Packet} {D : P.Rows} {E : D.RegularInput}
  {B : Out E} {M : B.Maximal}

section Graph

variable {G H J I L V W : Type} [Group G] [Group H] [Finite H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
  {r : J → G} {χ : G →* ℂ} {X : Graph r χ ρ I} [Finite I]
  (F : Goldie X σ L) (φ : H →* G)

include F in
/-- A surviving averaging column remains detectable in the Goldie
quotient. An invariant coordinate, rather than the image of an arbitrary
fixed vector, prevents cancellation. -/
theorem survives (gen : Subgroup.closure {h | ∃ j, φ h = r j} = ⊤)
    (i : I) (hi : reynolds ρ φ (X.b i) ≠ 0) : inducedMultiplicity φ 1 σ ≠ 0 := by
  have hn (s : H) (j : J) (hs : φ s = r j) : j ∉ X.descent i := by
    intro hj
    have he := par_right (ρ.comp φ) ⊤ ⟨s,Subgroup.mem_top _⟩ (X.b i)
    change reynolds ρ φ (ρ (φ s) (X.b i)) = _ at he
    rw [hs,X.neg i j hj,map_neg] at he
    have hh : (2 : ℂ) • reynolds ρ φ (X.b i) = 0 := by
      rw [two_smul,← neg_eq_iff_add_eq_zero]
      exact he
    exact hi ((smul_eq_zero.mp hh).resolve_left (by norm_num))
  let l := F.cell i
  have hf (h : H) : ∀ x, F.rank.coord l (σ (φ h) x) = F.rank.coord l x := by
    refine Cartans.OrbitTable.generators_induction gen
      (fun s ↦ ∀ x, F.rank.coord l (σ (φ s) x) = F.rank.coord l x) ?_ ?_ ?_ h
    · rintro s ⟨j,hs⟩ x
      rw [hs]
      exact F.graph.coord _ _ (show j ∉ F.desc (F.cell i) by rw [← F.constant]; exact hn s j hs) x
    · intro x
      rw [map_one,map_one]
      rfl
    · intro s t hs ht x
      rw [map_mul,map_mul]
      exact (hs _).trans (ht x)
  let := Fintype.ofFinite (⊤ : Subgroup H)
  refine (detects σ φ F.rank).mpr ⟨l,l,?_⟩
  change F.rank.coord l (reynolds σ φ (F.rank l)) ≠ 0
  rw [reynolds,par_apply,map_sum]
  rw [sum_congr rfl (fun s _ ↦ hf s.val (F.rank l))]
  simp only [Basis.coord_apply,Basis.repr_self_apply,
    ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [← Nat.card_eq_fintype_card]
  exact complex_card_ne_zero _

end Graph

/-- The actual reflection space from the neutral element. -/
abbrev LettersOf (P : Packet) := (Bpart P.xs P.s).I ⊕ (Gpart P.xs P.s).I

def ambient (P : Packet) : P.G →* SignedPerm (LettersOf P) :=
  (integral P.xs P.s).subtype.comp
    (P.coordinates.ambient.trans (integralEquiv P.xs P.s)).toMonoidHom

theorem ambient_injective (P : Packet) : Function.Injective (ambient P) :=
  Subtype.val_injective.comp (P.coordinates.ambient.trans (integralEquiv P.xs P.s)).injective

abbrev line (P : Packet) := characterLine (P.ε.comp P.φ)

theorem line_simple (P : Packet) : (line P).IsIrreducible := by
  apply simple_of_end
  have he : characterSpace (P.ε.comp P.φ) (line P) = ⊤ :=
    top_unique (fun _ _ _ ↦ rfl)
  rw [(characterEquiv _ _).finrank_eq,he,finrank_top,finrank_self]

namespace Cells

variable (C : Cells D)

/-- Interpretation of the fake degree as first occurrence and classical
univalence of special representations, in the common polynomial algebra. -/
structure Polynomial : Prop where
  least (l) (d) : occurrence (ambient P) (P.res.action l) d ≠ 0 → C.fake l ≤ d
  special (l) : P.special l → First (occurrence (ambient P) (P.res.action l)) (C.fake l)

theorem twist_mult (l : P.L) :
    inducedMultiplicity P.φ (P.ε.comp P.φ) (P.res.action (C.sign l)) = weight P.res P.φ l :=
  sign_restriction (S := P.res) P.ε C.sign C.act l

theorem weight_sign (l : P.L) :
    inducedMultiplicity P.φ (P.ε.comp P.φ) (P.res.action l) = weight P.res P.φ (C.sign l) := by
  exact (congrArg (fun b ↦ inducedMultiplicity P.φ (P.ε.comp P.φ) (P.res.action b))
    (C.twice_sign l).symm).trans (C.twist_mult (C.sign l))

include C in
theorem special_weight :
    weight P.res P.φ (headLabel D M.t.1) ≠ 0 := by
  obtain ⟨⟨z,i⟩,hi,he⟩ := M.inside
  change M.t.1 = z at he
  subst z
  apply survives (C.goldie M.t.1) P.φ E.stabilizer.simple M.t.2
  rw [C.basis]
  intro hz
  have hj := (B.mem _ _).mp hi
  rw [entry D M.t.1 M.t.2 i,hz] at hj
  exact hj (by simp)

end Cells

namespace Geometry

variable (A : Geometry M) (C : Cells D) (hh : A.Hotta C)

include hh in
/-- The multiplicity statement (3.23) on every irreducible of the
integral Weyl group, with the true parabolic multiplicity on the left. -/
theorem prop_3_33_mult (l : P.L) (z : D.highest.C)
    (hz : P.family (C.sign l) = P.family (headLabel D z)) :
    (if 2 * (C.fake (headLabel D z) : ℤ) = threshold P then
        inducedMultiplicity P.φ (P.ε.comp P.φ) (P.res.action (C.sign l)) else 0) =
      if Active P.res P.allowed P.φ l then 1 else 0 := by
  rw [C.twist_mult]
  by_cases hw : weight P.res P.φ l = 0
  · simp [Active,hw]
  let T := P.coordinates.catalogue P.res P.orbit P.i
  obtain ⟨p,q,a,b,_,_,he⟩ := T.fromLabel l
  have hg := A.geometricCut C hh
  have cut : T.Cutoff P.allowed := hg
  rw [← C.symbol _ _ _ _ _ he z hz]
  simp only [← (positive P l p q a b he hw).2,← hg _ _ _ _ _ he hw]
  by_cases ha : P.allowed l
  · rw [ite_eq_left ha,ite_eq_left (show Active P.res P.allowed P.φ l from ⟨ha,hw⟩)]
    exact (T.active_code cut ⟨ha,hw⟩).2
  · simp [Active,ha]

include hh in
theorem unique_special (l : P.L) :
    P.special l ∧ Active P.res P.allowed P.φ l ↔ l = headLabel D M.t.1 := by
  constructor
  · rintro ⟨hs,ha,hw⟩
    exact C.unique _ _ hs ((A.top_iff C hh _ hw).mp ha)
  · rintro rfl
    have hw := C.special_weight (M := M)
    exact ⟨D.highest.order.distinguished _,(A.top_iff C hh _ hw).mpr rfl,hw⟩

include C in
/-- Twice the degree of the sign-twisted special character equals the numerical threshold. -/
theorem special_degree :
    2 * (C.fake (C.sign (headLabel D M.t.1)) : ℤ) = threshold P := by
  let l := headLabel D M.t.1
  obtain ⟨p,q,a,b,_,_,he⟩ := (P.coordinates.catalogue P.res P.orbit P.i).fromLabel l
  obtain ⟨z,hz⟩ := C.head (C.sign l) (C.stable _ (D.highest.order.distinguished _))
  have ht := top_degree (M := M) C he (C.special_weight (M := M)) rfl
  rw [C.symbol _ _ _ _ _ he z (congrArg P.family hz),← hz] at ht
  exact ht

include hh in
/-- Below or at this degree, the sign character in the polynomial
restriction can only pass through one label of the integral Weyl group. -/
theorem only_path (polydata : C.Polynomial) (l : P.L) (d : ℕ)
    (hd : d ≤ C.fake (C.sign (headLabel D M.t.1)))
    (ho : occurrence (ambient P) (P.res.action l) d ≠ 0)
    (hw : weight P.res P.φ (C.sign l) ≠ 0) :
    l = C.sign (headLabel D M.t.1) := by
  have hf := polydata.least l d ho
  obtain ⟨k,t,hk,ht,hkt⟩ := C.read l l le_rfl
  obtain ⟨p,q,a,b,_,_,he⟩ := (P.coordinates.catalogue P.res P.orbit P.i).fromLabel (C.sign l)
  have hs : P.family (C.sign (C.sign l)) = P.family (headLabel D k.1) := by
    rw [C.twice_sign]
    exact (D.highest.order.covers _ _ hk).symm
  have hl := positive P _ _ _ _ _ he hw
  have hp := special_degree (M := M) C
  have hq := C.symbol _ _ _ _ _ he k.1 hs
  have hc := C.lowest k l (Cells.occurs_above k t l hkt ht)
  have hle := hl.1
  have eql : l = headLabel D k.1 := hc.resolve_right (by omega)
  have heql := congrArg C.fake eql
  have hs' : P.special l := eql.symm ▸ D.highest.order.distinguished _
  have heq := (A.unique_special C hh (C.sign l)).mp
    ⟨C.stable l hs',(A.geometricCut C hh _ _ _ _ _ he hw).mpr (hl.2.mpr (by omega)),hw⟩
  exact (C.twice_sign l).symm.trans (congrArg C.sign heq)

include hh in
theorem special_copy : weight P.res P.φ (headLabel D M.t.1) = 1 := by
  let T := P.coordinates.catalogue P.res P.orbit P.i
  have cut : T.Cutoff P.allowed := A.geometricCut C hh
  exact (T.active_code cut ((A.unique_special C hh _).mpr rfl).2).2

include hh in
theorem first (polydata : C.Polynomial) :
    First (occurrence ((ambient P).comp P.φ) (line P))
      (C.fake (C.sign (headLabel D M.t.1))) := by
  intro d hd
  let l := headLabel D M.t.1
  let ρ := (poly (LettersOf P) d).comp (ambient P)
  have he : occurrence ((ambient P).comp P.φ) (line P) d =
      inducedMultiplicity P.φ (P.ε.comp P.φ) ρ := by
    rw [inducedMultiplicity_eq,← (characterEquiv _ _).finrank_eq]
    rfl
  rw [he,P.res.induction,sum_eq_single_of_mem (C.sign l) (mem_univ _)]
  · rw [C.twist_mult,A.special_copy C hh,mul_one]
    exact polydata.special _ (C.stable l (D.highest.order.distinguished _)) d hd
  · intro n _ hn
    rw [C.weight_sign]
    by_cases hz : P.res.mult ρ n = 0
    · rw [hz,zero_mul]
    · rw [show weight P.res P.φ (C.sign n) = 0 from
        by_contra fun hw ↦ hn (A.only_path C hh polydata n d hd hz hw),mul_zero]

include hh in
/-- The Goldie rank label of the maximal ideal, before the final
sign twist, is the actual j-induction of the stabilizer sign character. -/
theorem prop_3_33_j (polydata : C.Polynomial) :
    IsJ P.φ (ambient P) (line P) (P.res.action (C.sign (headLabel D M.t.1)))
      (C.fake (C.sign (headLabel D M.t.1))) := by
  refine ⟨P.incl,ambient_injective P,line_simple P,P.res.simple _,A.first C hh polydata,
    polydata.special _ (C.stable _ (D.highest.order.distinguished _)),?_⟩
  have he := C.twist_mult (headLabel D M.t.1)
  rw [inducedMultiplicity_eq,← (characterEquiv _ _).finrank_eq] at he
  exact he.trans (A.special_copy C hh)

/-- The support in Definition 3.34 read from the classical
truncation at the stabilizer sign degree, before discarding weights.
Neither the associated variety nor the geometric cutoff occurs here. -/
def jSupport : Finset P.L :=
  univ.filter fun l ↦ ∃ z : D.highest.C,
    P.family (C.sign l) = P.family (headLabel D z) ∧
    2 * (C.fake (headLabel D z) : ℤ) = threshold P ∧
    inducedMultiplicity P.φ (P.ε.comp P.φ) (P.res.action (C.sign l)) ≠ 0

include hh in
theorem mem_jSupport (l : P.L) :
    l ∈ jSupport C ↔ Active P.res P.allowed P.φ l := by
  simp only [jSupport,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨z,hz,ht,hw⟩
    have hm := A.prop_3_33_mult C hh l z hz
    rw [ite_eq_left ht] at hm
    by_contra hn
    rw [ite_eq_right hn] at hm
    exact hw hm
  · intro ha
    obtain ⟨z,hz⟩ := C.cover (C.sign l)
    refine ⟨z,hz,?_,?_⟩
    · have hm := A.prop_3_33_mult C hh l z hz
      rw [ite_eq_left ha] at hm
      by_contra hn
      rw [ite_eq_right hn] at hm
      exact zero_ne_one hm
    · rw [C.twist_mult]
      exact ha.2

include hh in
theorem thin_on_support {l : P.L} (hl : l ∈ jSupport C) :
    Continuation.weight P.res P.φ l = 1 := by
  let T := P.coordinates.catalogue P.res P.orbit P.i
  have hc : T.Cutoff P.allowed := A.geometricCut C hh
  exact (T.active_code hc ((A.mem_jSupport C hh l).mp hl)).2

include hh in
/-- Both loss terms vanish. This uses the classical comparison and
works for every continuation multiplicity function. -/
theorem weighted_eq_jSupport (m : P.L → ℕ) :
    (∑ l with P.allowed l, m l * Continuation.weight P.res P.φ l) =
      ∑ l ∈ jSupport C, m l := by
  have hr : Retained P.res P.allowed P.φ (jSupport C) m :=
    fun l hl _ ↦ (A.mem_jSupport C hh l).mp hl
  rw [retained_split hr]
  have h₁ : ∑ l ∈ jSupport C, m l * (Continuation.weight P.res P.φ l - 1) = 0 := by
    apply sum_eq_zero
    intro l hl
    rw [A.thin_on_support C hh hl,Nat.sub_self,mul_zero]
  have h₂ : ∑ l ∈ univ.filter P.allowed \ jSupport C,
      m l * Continuation.weight P.res P.φ l = 0 := by
    apply sum_eq_zero
    intro l hl
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hl
    have hz : Continuation.weight P.res P.φ l = 0 := by
      by_contra h
      exact hn ((A.mem_jSupport C hh l).mpr ⟨(mem_filter.mp ha).2,h⟩)
    rw [hz,mul_zero]
  rw [h₁,h₂,add_zero,add_zero]

end Geometry

end BMSZ.Theory.Packet.Source
