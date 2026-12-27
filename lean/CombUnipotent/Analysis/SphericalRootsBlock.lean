import CombUnipotent.Analysis.SphericalRootsWall

/-! # Full rank-one subspaces in a contracting chart -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Topology

variable {R : Signature} {n : ℕ} {o : Order R n} {P : Simple R}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Axis G R}

/-- A weight-preserving placement of the two root blocks. It may include
the changes of scale required by the row normalization. -/
structure Block (o : Order R n) (P : Simple R) where
  e : Shell.Space P.m P.n →L[ℝ] Coord n
  inj : Function.Injective e
  scale : ∀ t x, dilate (w o t) (e x) = e (Shell.shrink (P.α t) x)

namespace Block

def restrict (o : Order R n) (P : Simple R) : Coord n →L[ℝ] (P.active o → ℝ) :=
  ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.proj i.val)

theorem restrict_inj {x y : Coord n} (hx : dilate (w o P.wall) x = x)
    (hy : dilate (w o P.wall) y = y) (h : restrict o P x = restrict o P y) : x = y := by
  funext i
  by_cases hi : w o (P.reflect (height R)) i < 0
  · exact congrFun h ⟨i,hi⟩
  rw [P.zero_off o hx i hi,P.zero_off o hy i hi]

variable (D : Block o P)

theorem fixed (x : Shell.Space P.m P.n) : dilate (w o P.wall) (D.e x) = D.e x := by
  rw [D.scale,P.wall_zero]
  congr 1
  ext <;> simp [Shell.shrink,dilate]

theorem onto : Function.Bijective ((restrict o P).comp D.e) := by
  have hi : Function.Injective ((restrict o P).comp D.e) :=
    fun x y h ↦ D.inj (restrict_inj (D.fixed x) (D.fixed y) h)
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ((restrict o P).comp D.e).toLinearMap) ?_).mp hi⟩
  simp only [Shell.Space,Coord,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,
    P.active_card]

def coordinates :=
  (LinearEquiv.ofBijective ((restrict o P).comp D.e).toLinearMap D.onto).toContinuousLinearEquiv

def extract := D.coordinates.symm.toContinuousLinearMap.comp (restrict o P)

theorem read {x : Coord n} (hx : dilate (w o P.wall) x = x) :
    D.e (D.extract x) = x :=
  restrict_inj (D.fixed _) hx (D.coordinates.apply_symm_apply _)

theorem recover (x : Shell.Space P.m P.n) : D.extract (D.e x) = x :=
  D.inj (D.read (D.fixed x))

variable (E : Germ A o)

def u (x : Shell.Space P.m P.n) := E.u (D.e x)

theorem cont : Continuous (D.u E) := E.cont.comp D.e.continuous

theorem zero : D.u E 0 = 1 := by rw [u,map_zero,E.zero]

theorem injective : Function.Injective (D.u E) := E.injective.comp D.inj

theorem scaled (t : Coord R.rank) (x : Shell.Space P.m P.n) :
    (A.a t)⁻¹ * D.u E x * A.a t = D.u E (Shell.shrink (P.α t) x) := by
  rw [u,u,E.scale,D.scale]

theorem invariant (x : Shell.Space P.m P.n) :
    (A.a P.wall)⁻¹ * D.u E x * A.a P.wall = D.u E x := by
  rw [u,E.scale,D.fixed]

abbrev Pair (P : Simple R) := Shell.Space P.m P.n × Shell.Space P.m P.n

def law (x : Pair P) := D.extract (E.law (D.e x.1,D.e x.2))

theorem law_mul (x y : Shell.Space P.m P.n) : D.u E (D.law E (x,y)) = D.u E x * D.u E y := by
  have hs : dilate (w o P.wall) (E.law (D.e x,D.e y)) = E.law (D.e x,D.e y) := by
    apply E.injective
    rw [← E.scale,E.law_mul]
    change _ = D.u E x * D.u E y
    simpa only [u,mul_assoc,mul_inv_cancel_left] using
      congrArg₂ (· * ·) (D.invariant E x) (D.invariant E y)
  exact (congrArg E.u (D.read hs)).trans (E.law_mul _ _)

theorem law_cont : Continuous (D.law E) := by
  have hd : Continuous E.law :=
    E.inv_cont.comp ((E.coordinates.continuous.comp continuous_fst).mul
      (E.coordinates.continuous.comp continuous_snd))
  exact D.extract.continuous.comp (hd.comp ((D.e.continuous.comp continuous_fst).prodMk
    (D.e.continuous.comp continuous_snd)))

theorem law_strict : ∃ L : Pair P →L[ℝ] Shell.Space P.m P.n,
    HasStrictFDerivAt (D.law E) L 0 := by
  obtain ⟨L,hL⟩ := E.law_smooth
  let f := D.e.prodMap D.e
  have h : HasStrictFDerivAt E.law L (f 0) := by rw [map_zero]; exact hL
  exact ⟨_,D.extract.comp_hasStrictFDerivAt (h.comp (f := ⇑f) 0 f.hasStrictFDerivAt)⟩

theorem law_scale (s : ℝ) (x y : Shell.Space P.m P.n) :
    D.law E (Shell.shrink s x, Shell.shrink s y) = Shell.shrink s (D.law E (x,y)) := by
  have he : P.α ((s / 2) • P.v) = s := by rw [map_smul,smul_eq_mul,P.coroot]; ring
  apply D.injective E
  rw [D.law_mul,← he,← D.scaled,← D.scaled,← D.scaled,D.law_mul]
  simp only [mul_assoc,mul_inv_cancel_left]

theorem left (x : Shell.Space P.m P.n) : D.law E (0,x) = x := by
  apply D.injective E
  rw [D.law_mul,D.zero,one_mul]

theorem right (x : Shell.Space P.m P.n) : D.law E (x,0) = x := by
  apply D.injective E
  rw [D.law_mul,D.zero,mul_one]

end Block
end BMSZ.Analysis.Positive.ClassicalRoots
