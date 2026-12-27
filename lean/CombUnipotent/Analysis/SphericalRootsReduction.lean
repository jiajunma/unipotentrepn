import CombUnipotent.Analysis.SphericalRootsReversed

/-! # Height of every Iwasawa factorization of a simple reflection times a root element -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

variable [IsTopologicalGroup G] (hn : M.Native)
    {u : M.compact} (hr : Block.Reflects (axis M h.seed hn) P u)
    {x y : Block.X P} {t : Coord R.rank} {k : M.compact}
    (he : (u:G) * unip h P hn x = unip h P hn y * h.seed.radial M t * k)

include hr he in
theorem diagonal (i) (hi : Minor h.seed P i) :
    entry h.seed i i (gram C (horiz h P x) (vert h P x)) =
      (exp (exponent h.seed (P.reflect (-(t+t))) i) : ℂ) := by
  have hx : Deg h.seed P 1 (horiz h P y) := horizontal h P y.1
  have hz : Deg h.seed P 2 (vert h P y) := vertical h P y.2
  have hx' := (hx.theta.opp).turned hr
  have hz' := (hz.theta.opp).turned hr
  rw [neg_neg] at hx' hz'
  rw [← unip_gram h P hn,reverse hr k he,unip_theta,unip_inv,turn_quad,turn_quad,entry_apply,
    mul_apply_eq_comp,hi.trivial hx' hz',mul_apply_eq_comp,hi.drop (hx.turned hr) (hz.turned hr),
    h.seed.scale_basis,map_smul]
  simp only [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_eq_same,
    smul_eq_mul,mul_one]
  rfl

include hr he in
theorem projected :
    P.reflect (-(t+t)) = (-(2 * Shell.height x)) • P.v := by
  exact read_axis (gram_clean (H := h.seed) (P := P)
    (X := horiz h P x) (Z := vert h P x)
    (r := ((∑ i, x.1 i ^ 2:ℝ):ℂ)) (z := (((∑ i, x.2 i ^ 2)/2:ℝ):ℂ))
    (horizontal_bracket h P x.1) (vertical_bracket h P x.2)
    (horizontal h P x.1) (vertical h P x.2) (diagonal h P hn hr he))

include hr he in
theorem height_eq : t = (-Shell.height x) • P.v := by
  have hh := congrArg P.reflect (projected h P hn hr he)
  rw [P.involutive,P.reflect_smul,Simple.reflect,P.coroot] at hh
  ext i
  have hv := congrFun hh i
  simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hv ⊢
  linarith

theorem reduction (I : ANCoordinates (axis M h.seed hn).B M.compact) :
    (place P).Reduction (nativeGerm h hn) M.compact := by
  intro r er v
  obtain ⟨z,s,l,e⟩ := decomposition (basis h) hn I _
    (wall_action hn r er (D := place P) (E := nativeGerm h hn) v)
    (place P) (nativeGerm h hn)
  have hs := height_eq h P hn er e
  exact ⟨z,l,by rw [hs] at e; exact e⟩


end BMSZ.Analysis.Positive.ClassicalRoots.Native
