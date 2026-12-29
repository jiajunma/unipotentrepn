import CombUnipotent.AC.Mean

/-! # The invariant functional on both sheets of a classical cover -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Analysis.SectionTen.Moment OrbitFibre ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q} {L U : Subgroup G}

omit [FiniteDimensional ℂ V] in
theorem polynomial_matrix {f : G → ℂ} (p : Poly V)
    (hp : ∀ g, ev (s.rep g).toLinearMap p = f g) : MatrixMap s f := by
  have h := MatrixMap.polynomial (s := s) (fun g ↦ Infinitesimal.point (s.rep g).toLinearMap)
    MatrixMap.coord p
  exact (show (fun g ↦ ev (s.rep g).toLinearMap p) = f from funext hp) ▸ h

omit [FiniteDimensional ℂ V] in
theorem matrix_mul {f g : G → ℂ} (hf : MatrixMap s f) (hg : MatrixMap s g) :
    MatrixMap s (fun x ↦ f x * g x) := hf.smul hg

/-- A scalar function on the cover is a sum of two matrix functions,
with the second multiplied by the vacuum. -/
theorem expand (hs : ClassicalCover s) {f : G → ℂ} (hf : f ∈ CoverRing.ring s) :
    ∃ a b : G → ℂ, MatrixMap s a ∧ MatrixMap s b ∧ ∀ g, f g = a g + s.vacuum g * b g := by
  obtain ⟨p,hp⟩ := hs.square
  have hsq : MatrixMap s (fun g ↦ s.vacuum g ^ 2) := polynomial_matrix p hp
  have plain (u : G → ℂ) (h : MatrixMap s u) :
      ∃ a b : G → ℂ, MatrixMap s a ∧ MatrixMap s b ∧ ∀ g, u g = a g + s.vacuum g * b g :=
    ⟨u,fun _ ↦ 0,h,MatrixMap.constant _,fun _ ↦ by rw [mul_zero,add_zero]⟩
  unfold CoverRing.ring at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    rcases i with i|(_|_)
    · exact plain _ (MatrixMap.coord ((finBasis ℂ (Module.End ℂ V)).coord i))
    · refine ⟨fun _ ↦ 0,_,MatrixMap.constant _,hsq.inv,?_⟩
      intro g
      change s.vacuum g⁻¹ = 0 + s.vacuum g * s.vacuum g⁻¹ ^ 2
      rw [zero_add,sq,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]
    refine ⟨fun _ ↦ 0,fun _ ↦ 1,MatrixMap.constant _,MatrixMap.constant _,?_⟩
    intro g
    rw [zero_add,mul_one]
    rfl
  | algebraMap c => exact plain _ (MatrixMap.constant c)
  | add f g _ _ hi hj =>
    obtain ⟨a,b,ha,hb,he⟩ := hi
    obtain ⟨c,d,hc,hd,ht⟩ := hj
    refine ⟨_,_,ha.add hc,hb.add hd,fun k ↦ ?_⟩
    rw [Pi.add_apply,he,ht,mul_add,add_add_add_comm]
  | mul f g _ _ hi hj =>
    obtain ⟨a,b,ha,hb,he⟩ := hi
    obtain ⟨c,d,hc,hd,ht⟩ := hj
    refine ⟨_,_,(matrix_mul ha hc).add (matrix_mul hsq (matrix_mul hb hd)),
      (matrix_mul ha hd).add (matrix_mul hb hc),fun k ↦ ?_⟩
    rw [Pi.mul_apply,he,ht]
    ring

theorem even (hs : ClassicalCover s) {c : G} (hc : s.rep c = 1) (hv : s.vacuum c = -1)
    {f : G → ℂ} (hf : f ∈ CoverRing.ring s) :
    MatrixMap s (fun g ↦ (f g + f (c*g)) / 2) := by
  obtain ⟨a,b,ha,hb,he⟩ := expand hs hf
  have eq : (fun g ↦ (f g + f (c*g)) / 2) = a := by
    funext g
    have h : s.rep (c*g) = s.rep g := by rw [map_mul,hc,one_mul]
    rw [he,he,ha.lift_eq h,hb.lift_eq h,map_mul,hv]
    ring
  rwa [eq]

def sheetProjection (c : L) : Module.End ℂ (L → ℂ) where
  toFun f g := (f g + f (c*g)) / 2
  map_add' f g := by
    funext h
    simp only [Pi.add_apply]
    ring
  map_smul' a f := by
    funext g
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

/-- An invariant functional on restrictions of *all* regular functions to
a projectable subgroup containing the kernel of the cover. -/
def HasMean (s : Cover G Q) (L : Subgroup G) : Prop :=
  ∃ R : Dual ℂ (L → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
    ∀ f ∈ CoverRing.ring s, ∀ g : L, R (fun k ↦ f (k.val*g.val)) = R (fun k ↦ f k.val)

theorem has_mean (hs : ClassicalCover s) (h : Projectable.{0} s L.subtype)
    (hl : ∀ c, s.rep c = 1 → c ∈ L) : HasMean s L := by
  obtain ⟨R,hR,hi⟩ := matrix_mean h
  rcases hs.sheets with ⟨p,hp⟩|⟨c,hc,hv,_⟩
  · refine ⟨R,hR,fun f hf ↦ hi f ?_⟩
    obtain ⟨a,b,ha,hb,he⟩ := expand hs hf
    have ht : MatrixMap s (fun g ↦ s.vacuum g) := polynomial_matrix p hp
    rw [show f = _ from funext he]
    exact ha.add (matrix_mul ht hb)
  let d : L := ⟨c,hl c hc⟩
  refine ⟨R.comp (sheetProjection d),fun z ↦ ?_,fun f hf g ↦ ?_⟩
  · have e : sheetProjection d (fun _ ↦ z) = fun _ ↦ z := by
      funext g
      change (z+z)/2 = z
      ring
    rw [LinearMap.comp_apply,e,hR]
  have eq : sheetProjection d (fun k : L ↦ f (k.val*g.val)) =
      fun k ↦ (f (k.val*g.val) + f (c*(k.val*g.val))) / 2 := by
    funext k
    change (f (k.val*g.val) + f (c*k.val*g.val)) / 2 = _
    rw [mul_assoc c]
  rw [LinearMap.comp_apply,eq]
  exact hi _ (even hs hc hv hf) g

end BMSZ.AC.Joint
