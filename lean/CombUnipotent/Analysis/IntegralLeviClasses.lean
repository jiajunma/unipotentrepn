import CombUnipotent.Analysis.IntegralLeviIrreducible

/-! # Admissible lines, their isomorphism classes and the marking bijection -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


variable {k : Kind} {η : G →* ℂ}

def Datum.model (e : Datum s x) : AdmissibleSpace s x ℂ where
  rep :=
    { toFun g := e.twist g • 1
      map_one' := by rw [map_one,one_smul]
      map_mul' g h := by rw [map_mul,smul_mul_assoc,mul_smul_comm,one_mul,smul_smul] }
  algebraic := by
    intro v φ
    obtain ⟨P,hP⟩ := e.polynomial
    refine ⟨P * MvPolynomial.C (φ v),fun g ↦ ?_⟩
    change φ (e.twist g • v) = _
    rw [map_smul,smul_eq_mul,map_mul,hP,ev,MvPolynomial.eval_C]
  square := by
    intro p hp j h v φ
    have he (z) :
        ((s.vacuum (j z))⁻¹ ^ 2) •
          (e.twist ⟨s.rep (j z),s.compact _,h.central z⟩ • (1 : Module.End ℂ ℂ))^2 =
        e.action (j z)^2 • (1 : Module.End ℂ ℂ) := by
      rw [smul_pow,one_pow,smul_smul,← mul_pow,← unvacuum_at _ (h.central z),
        inv_mul_cancel_left₀ (char_nonzero _ _)]
    simp only [MonoidHom.coe_mk,OneHom.coe_mk,he]
    have hφ (a b : ℂ) : φ (a * b) = a * φ b := map_smul φ a b
    simp only [LinearMap.smul_apply,one_apply_eq_self,smul_eq_mul,hφ]
    exact (e.square p hp j h).mul_const _

namespace AdmissibleSpace
variable (hr : Realizes C k) (hx : x ∈ C.p) (hn : IsNilpotent x)

def Equivalent (R : AdmissibleSpace s x Y) (S : AdmissibleSpace s x W) :=
  ∃ u : Y ≃ₗ[ℂ] W, ∀ g y, u (R.rep g y) = S.rep g (u y)

omit [FiniteDimensional ℂ V] in
theorem model_irreducible (e : Datum s x) : e.model.Irreducible :=
  ⟨inferInstance,fun Z _ ↦ by
    by_cases h : finrank ℂ Z = 0
    · exact Or.inl (Submodule.finrank_eq_zero.mp h)
    exact Or.inr (Submodule.eq_top_of_finrank_eq (by
      have := Submodule.finrank_le Z;rw [finrank_self ℂ] at *;omega))⟩

def character {R : AdmissibleSpace s x Y} (h : R.Irreducible) : Datum s x :=
  (R.line hr hx hn h).exists.choose

theorem apply_character {R : AdmissibleSpace s x Y} (h : R.Irreducible) (g) (v : Y) :
    R.rep g v = (character hr hx hn h).twist g • v :=
  (R.line hr hx hn h).exists.choose_spec g v

omit [FiniteDimensional ℂ Y] in
theorem model_character (e : Datum s x) :
    character hr hx hn (model_irreducible e) = e :=
  (e.model.line hr hx hn (model_irreducible e)).unique
    (apply_character hr hx hn _) (fun _ _ ↦ rfl)

theorem equivalent_iff {R : AdmissibleSpace s x Y} {S : AdmissibleSpace s x W}
    (h : R.Irreducible) (h' : S.Irreducible) :
    Equivalent R S ↔ character hr hx hn h = character hr hx hn h' := by
  constructor
  · rintro ⟨u,hu⟩
    apply Datum.ext
    apply MonoidHom.ext
    intro g
    have := h.1
    obtain ⟨y,hy⟩ := exists_ne (0 : Y)
    have hh := hu g y
    rw [apply_character hr hx hn h,apply_character hr hx hn h',map_smul] at hh
    exact smul_left_injective ℂ ((map_ne_zero_iff u u.injective).mpr hy) hh
  intro he
  let u : Y ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ (((R.irreducible_iff hr hx hn).mp h).trans
    ((S.irreducible_iff hr hx hn).mp h').symm)
  refine ⟨u,fun g y ↦ ?_⟩
  rw [apply_character hr hx hn h,apply_character hr hx hn h',he,map_smul]

theorem marked_iff (hc : Correction s η) {R : AdmissibleSpace s x Y}
    {S : AdmissibleSpace s x W} (h : R.Irreducible) (h' : S.Irreducible) :
    Equivalent R S ↔ Datum.label hr hx hn hc (character hr hx hn h) =
      Datum.label hr hx hn hc (character hr hx hn h') := by
  rw [(Datum.injective hr hx hn hc).eq_iff,equivalent_iff hr hx hn h h']

theorem marked_onto (hc : Correction s η) {R : AdmissibleSpace s x Y}
    (h : R.Irreducible) {F : ILS} (hf : Fits C x F) (ht : MYD.Typed k F) :
    ∃ S : AdmissibleSpace s x ℂ, ∃ h' : S.Irreducible,
      Datum.label hr hx hn hc (character hr hx hn h') = F.marked := by
  obtain ⟨e,_,he⟩ := (Datum.bijective hr hx hn hc ⟨character hr hx hn h⟩).surjOn
    (show F.marked ∈ {j | ∃ E : ILS, Fits C x E ∧ MYD.Typed k E ∧ E.marked = j} from
      ⟨_,hf,ht,rfl⟩)
  exact ⟨e.model,model_irreducible e,by rw [model_character,he]⟩
end AdmissibleSpace

end BMSZ.Analysis.SectionTen.Moment.Cycle
