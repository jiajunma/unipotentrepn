import CombUnipotent.Analysis.IntegralCycleFamilyGeometry

/-! # A common compact covering group on every member of the family -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot

variable {S A : ClassicalGroup} (a b : Two.CompactLine S.native.defining)
  (d : Two.CompactLine A.native.defining)

/-- The intermediate group in the doubling argument has no specified
painted label or infinitesimal character. Use only its matrix data. -/
abbrev GroupOf (S : ClassicalGroup) := group S.space S.sig.kind

def matrix (S : ClassicalGroup) : S.native.K →* S.space.complexK where
  toFun k := ⟨(S.native.defining.data.rep k.val).val,by
    have hk : (S.native.defining.data.rep k.val).val ∈ S.space.compactGroup := k.prop
    exact ⟨hk.1.1,hk.2⟩⟩
  map_one' := Subtype.ext (congrArg (fun A : S.space.realGroup ↦ A.val)
    (map_one S.native.defining.data.rep))
  map_mul' k l := Subtype.ext (congrArg (fun A : S.space.realGroup ↦ A.val)
    (map_mul S.native.defining.data.rep k.val l.val))

def factor : S.native.K →* ℂ where
  toFun x := if S.sig.kind = .M then a.value x else 1
  map_one' := by change (if S.sig.kind = .M then a.value 1 else 1) = 1; simp [a.one]
  map_mul' x y := by
    split
    · exact a.mul x x.prop y y.prop
    exact (one_mul _).symm

theorem delta_eq (x : S.native.K) :
    Two.gradeDet S.native.defining x = delta S.space (matrix S x) :=
  positive_det S.space (S.native.defining.data.rep x) x.prop

def compact : S.native.K →* GroupOf S :=
  ((matrix S).prod (factor a).toHomUnits).codRestrict (group S.space S.sig.kind) fun x ↦ by
    apply (SquareRoot.mem S.space S.sig.kind _ _).mpr
    change if S.sig.kind = .M then factor a x ^ 2 = delta S.space (matrix S x)
      else factor a x = 1
    split
    next hm => simpa [factor,hm,← delta_eq] using a.square hm _ x.prop
    next hm => simp [factor,hm]

theorem compact_eq : compact a = compact b := by
  apply MonoidHom.ext
  intro x
  refine SquareRoot.ext _ _ rfl ?_
  change factor a x = factor b x
  by_cases hm : S.sig.kind = .M
  · have h : b.value x = a.value x ^ (1:ℤ) :=
      a.lift b (j := MonoidHom.id S.G) hm hm S.onto (fun _ _ he ↦ he)
        (fun _ he ↦ he) (fun _ he ↦ he) 1 (fun _ _ ↦ (zpow_one _).symm) (.inl rfl) x.prop
    simpa only [factor,MonoidHom.coe_mk,OneHom.coe_mk,ite_eq_left hm,zpow_one] using h.symm
  simp [factor,hm]

theorem covers (e : ℤ) : Covers (cover S.space S.sig.kind e) (compact a) := by
  intro g hg
  obtain ⟨y,hy⟩ := S.native.cover.onto (S.matrix.rep.symm ⟨g,hg.1⟩)
  have he : (S.matrix.rep (S.native.cover.proj y)).val = g := by
    rw [hy,MulEquiv.apply_symm_apply]
  have hk : y ∈ S.native.K := by
    change (S.matrix.rep (S.native.cover.proj y)).val ∈ S.space.compactGroup
    rwa [he]
  exact ⟨⟨y,hk⟩,he⟩

theorem compact_line (h : Two.unitaryGrade S.sig.kind) (x : S.native.K) :
    line S.space S.sig.kind (compact a x) = a.value x := by
  rw [line]
  split
  next hm => exact (ite_eq_left hm : (if S.sig.kind = .M then a.value x else 1) = _)
  next hm =>
    have ht : S.sig.kind = .C ∨ S.sig.kind = .Dstar := h.imp_right (fun e ↦ e.resolve_left hm)
    exact ((a.det ht _ x.prop).trans (delta_eq x)).symm

abbrev src (S A : ClassicalGroup) :=
  cover A.space A.sig.kind (Two.exponent A.sig.kind (Two.imbalance S.sig))

abbrev tgt (S A : ClassicalGroup) :=
  cover S.space S.sig.kind (-Two.exponent S.sig.kind (Two.imbalance A.sig))

theorem src_covers (S : ClassicalGroup) : Covers (src S A) (compact d) := covers d _

theorem tgt_covers (A : ClassicalGroup) :
    Covers (dualCover (tgt S A)) (compact a) := covers a 0

theorem agreement {l : ℕ} {Ω : Oscillator (S.G × A.G) l} (h : Two.Normalized Ω a d) :
    PolynomialActions.CompactAgreement Ω (src S A) (tgt S A)
      S.native.defining.data.rep A.native.defining.data.rep
      A.native.K.subtype S.native.K.subtype (compact d) (compact a) := by
  refine ⟨fun _ ↦ rfl,fun _ ↦ rfl,fun y ↦ ?_,fun z ↦ ?_⟩
  · refine (h 1 (Kernel.compact _).one_mem _ y.prop).trans ?_
    rw [Two.zeta,a.one,one_zpow,one_mul,src,vacuum]
    by_cases hu : Two.unitaryGrade A.sig.kind
    · rw [compact_line d hu]
    rw [Two.exponent_zero hu,zpow_zero,zpow_zero]
  refine (h _ z.prop 1 (Kernel.compact _).one_mem).trans ?_
  rw [Two.zeta,d.one,one_zpow,mul_one,tgt,vacuum]
  by_cases hu : Two.unitaryGrade S.sig.kind
  · rw [compact_line a hu]
  rw [Two.exponent_zero hu,neg_zero,zpow_zero,zpow_zero]

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
