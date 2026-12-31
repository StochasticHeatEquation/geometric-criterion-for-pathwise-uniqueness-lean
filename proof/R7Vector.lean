import R7Reader
import R7Atom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Zoom.Jump (markUnit)

omit [F.IsRightContinuous] in
theorem marked_vector (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (t : ℝ≥0) {u : Paths.Field (Sample α)} {v : Paths.Field Ω}
    {M : ℝ≥0 → Sample α → Conv.Space} {J : ℝ≥0 → Ω → Conv.Space}
    (he : ∀ᵐ ω ∂P, ∀ d y, u d (picked N s hh x hc ω) y = v d ω y)
    (j : Tail.Jump Conv.basis (driver α) (Conv.integrand t 1 u) 0 t univ M)
    (k : Tail.Jump Conv.basis N (Conv.integrand t 1 v) 0 t univ J) :
    let R := picked N s hh x hc
    ∀ᵐ ω ∂P, (N.N ω ∉ Gate.beforeLow α s hh x hc → M t (R ω) = J t ω) ∧
      ∀ p, Gate.first (Gate.actualBand α s hh x hc) p (N.N ω) →
        Gate.rank α c (p.2.2 / markUnit α h) < 1/2 →
          M t (R ω) = atomJump α h c v ω p t + J t ω := by
  intro R
  have h (i : _) := edited_integrals (picked_ae N s hh x hc)
    (picked_replaced N s hh x hc _) (by
      filter_upwards [he] with ω h p
      simp only [markedSlice,Tail.component,Conv.integrand,h]) (j.2.2 i) (k.2.2 i)
  filter_upwards [ae_all_iff.mpr h] with ω e
  constructor
  · intro hn
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    exact (e i t).trans (by rw [effect_out N s hh x hc _ ω hn t,add_zero])
  · intro p hp hl
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_add_right]
    refine (e i t).trans ?_
    rw [add_comm]
    exact congrArg (· + ⟪Conv.basis i,J t ω⟫_ℝ)
      (effect_atom N s hh x hc v t (Conv.basis i) ω hp hl)

theorem marked_horizon (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (t : ℝ≥0) :
    let v := leftDensity (Strong.track (upperReader N r μ L T))
    let R := picked N s hh x hc
    let V := amplitude b.scheme γ v
    ∃ (M : ℝ≥0 → Sample α → Conv.Space) (J : ℝ≥0 → Ω → Conv.Space), Tail.Jump Conv.basis N (Conv.integrand t 1 V) 0 t univ J ∧
      ∀ᵐ ω ∂P, (∀ᵐ q ∂Clock.spaceTime t, (v q.1.toNNReal ω q.2 : ℝ) =
        HeatStart.evolve μ q.1 q.2 + M t (R ω) q) ∧
      (N.N ω ∉ Gate.beforeLow α s hh x hc → M t (R ω) = J t ω) ∧
      ∀ p, Gate.first (Gate.actualBand α s hh x hc) p (N.N ω) →
        Gate.rank α c (p.2.2 / markUnit α h) < 1/2 →
          M t (R ω) = atomJump α h c V ω p t + J t ω := by
  intro v R V
  let z := standardReader α r μ
  let u := leftDensity (Strong.track z)
  have sol := Strong.realize_marked (driver α) μ (b:=b) ha hr
  have eq : ClockRoot.MarkedEquation (driver α) b.scheme γ μ (Strong.track z) u :=
    ⟨sol.data,sol.equation⟩
  obtain ⟨M,j,hm⟩ := Conv.RootPath.marked_mild eq t
  have hv := upper_predictable N (b:=b) ha hr p
  obtain ⟨J,k⟩ := Tail.jump_exists Conv.basis N
    (Conv.integrand_pred (amplitude_pred b.scheme γ hv) t 1) MeasurableSet.univ
    (upper_clock N (b:=b) ha hr p t)
  refine ⟨M,J,k,?_⟩
  have H := marked_vector N s hh x hc t (amplitude_eq N (b:=b) ha hr p) j k
  filter_upwards [H,picked_ae N s hh x hc hm,reader_eq N (b:=b) ha hr p] with ω E em eu
  refine ⟨?_,E⟩
  filter_upwards [em.2.2.2] with q e
  have h : u q.1.toNNReal (R ω) q.2 = v q.1.toNNReal ω q.2 :=
    congrArg (fun z : Strong.Cad => SHEUnified.Group22.PathReader.fromPath q.1.toNNReal z.val q.2) eu
  rw [← h]
  exact e

end DotCM.Fields
#check @DotCM.Fields.marked_vector
#print axioms DotCM.Fields.marked_vector
#check @DotCM.Fields.marked_horizon
#print axioms DotCM.Fields.marked_horizon
