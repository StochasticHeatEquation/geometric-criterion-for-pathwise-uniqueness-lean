import Unified.L15Boundary.Splice
import Unified.L15Boundary.Hit
import Unified.Local17.ZoomStart
import Unified.Local17.ZoomJumpStart

/-! Uniform constants precede the restart law and both scales. Only the
pointwise hypotheses on the observable are needed from the spectral witness. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter SheTheorem Unified
open CriticalGeometry SHEClosed.Joint SHEClosed.Actual Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section

namespace SHEUnified.BoundaryFive
universe v
local notation "FM" => FiniteMeasure ℝ
local notation "Law" => Unified.Local17.Physical.Law

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}
    {K : Law} {Φ : FM → ℝ} {α γ k T ρ A D θ M b : ℝ}

variable {s r x y : ℝ}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem single_of_path (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (hk : 0 ≤ k) (hs : 0 < s) (hr : r ∈ Icc (s/2) s) (mf : Measurable Φ)
    (sq : Integrable (fun w => Φ (focus r k x (X (s-r).toNNReal w))^2) P ∧
      (∫ w, Φ (focus r k x (X (s-r).toNNReal w))^2 ∂P) ≤ M * wide 128 (focus s k x μ)^2) :
    Single (P.map (X (s-r).toNNReal)) μ Φ s r k (max 0 M) x := by
  have eq : r + ((s-r).toNNReal : ℝ) = s := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hr.2)]
    ring
  obtain ⟨hi,hu⟩ := shortMean path.initial mean hk hs hr eq x
  have mx : AEMeasurable (X (s-r).toNNReal) P :=
    (path.adapted.measurable (i := (s-r).toNNReal)).aemeasurable
  have m₁ : Measurable (fun ν => Φ (focus r k x ν)^2) := (mf.comp (focusMeas _ _ _)).pow_const _
  have m₂ : Measurable (fun ν => heatMoment (focus r k x ν) 128) :=
    (heatMomentMeas (by norm_num : (0:ℝ) < 128)).comp (focusMeas _ _ _)
  exact ⟨(integrable_map_measure m₁.aestronglyMeasurable mx).mpr sq.1,
    (integral_map mx m₁.aestronglyMeasurable).trans_le
      (sq.2.trans (mul_le_mul_of_nonneg_right (le_max_right 0 M) (sq_nonneg _))),
    (integrable_map_measure m₂.aestronglyMeasurable mx).mpr hi,
    (integral_map mx m₂.aestronglyMeasurable).trans_le hu⟩

set_option maxHeartbeats 1600000 in
/-- The actual two noise classes supply both the short square and the price
at the general elapsed time s-r, with the same terminal law. -/
theorem actual_replacements (law : Local17.Physical.actualLaw.{v} K α γ)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ π : FM, π ≠ 0 → ∀ s r : ℝ, 0 < s → r ∈ Ico (s/2) s →
      let k := scaling α γ
      let L := K (s-r).toNNReal π
      (∀ x, Single L π Φ s r k M x) ∧
      ∀ x y, replacements L r k x y (sidePrice π s k x y) (sidePrice π s k y x) := by
  rcases law with ⟨g,rfl,rfl,ex⟩ | ⟨a,g,rfl,rfl,ex⟩
  · obtain ⟨n,hn⟩ := enoughBands g.2
    refine ⟨max 0 (squarePrice (scaling 2 γ) (whiteBound γ 1) n),le_max_left _ _,?_⟩
    intro π hπ s r hs hr
    obtain ⟨S,mS,Q,ip,G,rc,fc,W,Y,z,h⟩ := ex π hπ
    have eq : r + ((s-r).toNNReal : ℝ) = s := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le)]
      ring
    have hrr : r ∈ Icc (s/2) s := ⟨hr.1,hr.2.le⟩
    dsimp only
    rw [← Shift.white_from_state (Shift.white_start_iff.mp h).2]
    refine ⟨fun x => ?_, SHEUnified.Group11.Splice.white h.weakSolution hs hr⟩
    exact single_of_path h.paths (gaussianBackwardHeat h.weakSolution)
      (scalingPositive (by norm_num) le_rfl g.2) hs hrr mf
      (whiteShortSquare h ex hn hs hrr eq x mf dom)
  · obtain ⟨n,hn⟩ := enoughBands g.2
    refine ⟨max 0 (squarePrice (scaling a.val γ) (jumpBound a γ 1) n),le_max_left _ _,?_⟩
    intro π hπ s r hs hr
    obtain ⟨S,mS,Q,ip,G,rc,fc,N,Y,z,h⟩ := ex π hπ
    have eq : r + ((s-r).toNNReal : ℝ) = s := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hr.2.le)]
      ring
    have hrr : r ∈ Icc (s/2) s := ⟨hr.1,hr.2.le⟩
    dsimp only
    rw [← Shift.jump_from_state (Shift.jump_start_iff.mp h).2]
    refine ⟨fun x => ?_, SHEUnified.Group11.Splice.jump h.weakSolution hs hr⟩
    exact single_of_path h.paths (stableBackwardHeat h.weakSolution)
      (scalingPositive a.property.1 a.property.2.le g.2) hs hrr mf
      (jumpShortSquare h ex hn hs hrr eq x mf dom)

theorem boundary_covariance_kernel (law : Local17.Physical.actualLaw.{v} K α γ)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < θ) (reg : spectralHolder Φ D θ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (π : FM) (s r x y : ℝ),
      0 < s → r ∈ Icc (s/2) s → x ≠ y →
      |covAt (K (s-r).toNNReal π) Φ r (scaling α γ) x y| ≤
        covCost π s (scaling α γ) x y C c := by
  obtain ⟨M,hm,hM⟩ := actual_replacements law mf dom
  let C := 3*spliceC D (budget (scaling α γ) M)
  let c := spliceRate (1/2048) θ
  have hp : 0 < C := by unfold C spliceC budget; positivity
  have hc : 0 < c := by unfold c spliceRate; positivity
  refine ⟨C,c,hp,hc,?_⟩
  intro π s r x y hs hr _
  have nn := covCost_nonneg π s (scaling α γ) x y hp.le c
  rcases hr.2.eq_or_lt with e|lt
  · subst r
    rw [sub_self,Real.toNNReal_zero,((Local17.Physical.actual_states law).1 π).zero,
      covAt_dirac _ mf,abs_zero]
    exact nn
  by_cases z : π = 0
  · subst π
    rw [(Local17.Physical.actual_states law).2.2,covAt_dirac _ mf,abs_zero]
    exact nn
  obtain ⟨one,rep⟩ := hM π z s r hs ⟨hr.1,lt⟩
  exact covAt_of_replacements hs hm mf dom ht reg (one x) (one y) (rep x y)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem zoom_L2 (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hr : 0 < r) (k T x : ℝ) : MemLp (atZoom Φ X k r T x) 2 P := by
  have m : Measurable (atZoom Φ X k r T x) :=
    mf.comp ((focusMeas _ _ _).comp path.adapted.measurable)
  have wi : Integrable (atZoom wideTest X k r T x) P := by
    unfold atZoom wideTest
    simp_rw [rawZoomMean _ k x hr (by norm_num : (0:ℝ) < 128)]
    exact (deterministicRead path.initial mean (T-r).toNNReal
      (show 0 < r*128 by positivity) x).1.const_mul _
  refine (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
    (((integrable_const (1:ℝ)).add wi).mono' (m.pow_const _).aestronglyMeasurable ?_)
  filter_upwards with w
  let ν := focus r k x (X (T-r).toNNReal w)
  change ‖Φ ν ^ 2‖ ≤ 1 + heatMoment ν 128
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [observableFourth dom ν,sq_nonneg (Φ ν ^ 2 - 1)]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem cov_projection (path : Paths.PathData P F α μ X u) (mean : backwardHeat P F X)
    (tr : ∀ t, Shift.Transition P F X t (K t))
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (hr : 0 < r) (le : r ≤ s) (st : s ≤ T) (k x y : ℝ) :
    let f := atZoom Φ X k r T x
    let g := atZoom Φ X k r T y
    let t := (T-s).toNNReal
    ∀ᵐ w ∂P, P[f*g | F t] w - P[f | F t] w * P[g | F t] w =
      covAt (K (s-r).toNNReal (X t w)) Φ r k x y := by
  have mx : Measurable (fun ν => Φ (focus r k x ν)) := mf.comp (focusMeas _ _ _)
  have my : Measurable (fun ν => Φ (focus r k y ν)) := mf.comp (focusMeas _ _ _)
  have fx := zoom_L2 path mean mf dom hr k T x
  have fy := zoom_L2 path mean mf dom hr k T y
  have e : T-s+(s-r) = T-r := by ring
  have px := futureProjection path.adapted (sub_nonneg.mpr st) (sub_nonneg.mpr le)
    (tr _) mx (by rw [e]; exact fx.integrable (by norm_num))
  have py := futureProjection path.adapted (sub_nonneg.mpr st) (sub_nonneg.mpr le)
    (tr _) my (by rw [e]; exact fy.integrable (by norm_num))
  have pxy := futureProjection path.adapted (sub_nonneg.mpr st) (sub_nonneg.mpr le)
    (tr _) (mx.mul my) (by rw [e]; exact fx.integrable_mul fy)
  rw [e] at px py pxy
  dsimp only
  filter_upwards [px,py,pxy] with w ex ey exy
  exact congrArg₂ (fun a b : ℝ => a - b) exy (congrArg₂ (fun a b : ℝ => a * b) ex ey)

set_option maxHeartbeats 1500000 in
/-- Conditional covariance for every original weak solution, including a
zero start and restart at time zero. Null sets are for fixed scales and centres. -/
theorem boundary_covariance (law : Local17.Physical.actualLaw.{v} K α γ)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (ht : 0 < θ) (reg : spectralHolder Φ D θ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      Power P F α γ μ X u → ∀ T s r x y : ℝ,
      0 < s → s ≤ T → r ∈ Icc (s/2) s → x ≠ y →
      let k := scaling α γ
      let f := atZoom Φ X k r T x
      let g := atZoom Φ X k r T y
      let t := (T-s).toNNReal
      ∀ᵐ w ∂P, |P[f*g | F t] w - P[f | F t] w * P[g | F t] w| ≤
        covCost (X t w) s k x y C c := by
  obtain ⟨C,c,hC,hc,bd⟩ := boundary_covariance_kernel law mf dom ht reg
  refine ⟨C,c,hC,hc,?_⟩
  intro Ω m P ip F fr fc μ X u sol T s r x y hs st hr xy
  have data : Paths.PathData P F α μ X u ∧ backwardHeat P F X ∧
      (∀ t, Shift.Transition P F X t (K t)) := by
    rcases power_kernel law sol with ⟨W,h,rfl,rfl⟩ | ⟨a,N,h,rfl,rfl⟩
    · exact ⟨Regularity.gaussian_paths h,gaussianBackwardHeat h,
        (Local17.Zoom.start_of_weak h).state_transition⟩
    · exact ⟨Regularity.stable_paths h,stableBackwardHeat h,
        (Local17.Zoom.Jump.start_of_local h).state_transition⟩
  dsimp only
  have p := cov_projection data.1 data.2.1 data.2.2 mf dom
    ((half_pos hs).trans_le hr.1) hr.2 st (scaling α γ) x y
  filter_upwards [p] with w hw
  rw [hw]
  exact bd _ s r x y hs hr xy

end SHEUnified.BoundaryFive
