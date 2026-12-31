import DF5Windows

/-! Single-window form of the low-height-to-clock transfer from
    ComparisonInputs.lean. Its explicit constant is uniform over both
    initial measures and all physical windows. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


universe w
attribute [local instance] rectangleProb slabTimeProb slabSpaceProb
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

variable {l x b A : ℝ} {ν : FiniteMeasure ℝ} {j : Driver} {Φ : FiniteMeasure ℝ → ℝ}

def LowAt (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X : Paths.Process Ω) (u : Paths.Field Ω) (α γ b k h l x A : ℝ) : Prop :=
  ∀ᵐ z ∂slab, ∀ᵐ w ∂P,
    P[(active (zoomHeight u h k l x) γ b z).indicator (fun _ => (1:ℝ)) |
      F (l-400*h).toNNReal] w ≤
        A * (1 + ∫ y, heatKernel (400+z.1) (z.2-y)
          ∂(startState X k h l x w : Measure ℝ)) ^ (-10*α)

def WindowLow (j : Driver) (γ b : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ {S : Type w} [mS : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
      {G : Filtration ℝ≥0 mS} [G.IsRightContinuous] [G.IsComplete Q]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process S} {u v : Paths.Field S},
      Coupled j Q G γ μ ν X Y u v →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ l : ℝ, 400*h < l → ∀ x : ℝ,
        let k := SHEClosed.Joint.scaling j.order γ
        LowAt Q G X u j.order γ b k h l x A ∧ LowAt Q G Y v j.order γ b k h l x A

def clockCost (α γ b A : ℝ) :=
  (∫ z, kernelFactor α γ b * A * 401^(10*α) * tiltedKernel α z ∂slab) + 1

theorem clockCost_pos (α γ : ℝ) (hb : 0 < b) (pA : 0 < A) : 0 < clockCost α γ b A := by
  exact add_pos_of_nonneg_of_pos (integral_nonneg fun z =>
    mul_nonneg (mul_nonneg (mul_nonneg (kernelFactorPos α γ hb).le pA.le) (by positivity))
      (mul_nonneg (heatKernel_nonneg _ _) (Real.exp_pos _).le)) zero_lt_one

theorem low_decay {Z : Paths.Process Ω} {i : Paths.Field Ω}
    (path : Paths.PathData P F α μ Z i)
    (pu : Paths.PredictableField F.predictable u) (pv : Paths.PredictableField F.predictable v)
    (ha : 1 < α) (ha' : α ≤ 2) (hg : 1 / α ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (hh : 0 < h) (pA : 0 < A) (ax : LowAt P F Z i α γ b k h l x A) (side : i = u ∨ i = v) :
    ∀ᵐ w ∂P, conditionalClock P F u v α γ b k h l x w ≤
      clockCost α γ b A * (1 + heatMoment (startState Z k h l x w) 1)^(-10*α) := by
  have : SFinite slab := by unfold slab; infer_instance
  unfold LowAt at ax
  let K := kernelFactor α γ b
  have pk : 0 < K := kernelFactorPos _ _ hb
  let M (z : ℝ × ℝ) := K * A * 401^(10*α) * tiltedKernel α z
  have iM : Integrable M slab := (tiltedIntegrable ha').const_mul _
  let f := zoomHeight u h k l x
  let g := zoomHeight v h k l x
  let I := zoomHeight i h k l x
  let N := startState Z k h l x
  let t := (l-400*h).toNNReal
  let D := fun w => (1 + heatMoment (N w) 1)^(-10*α)
  let R := fun w => intensity α γ b (f w) (g w)
  have pf (w z) : 0 ≤ f w z := by unfold f zoomHeight height; exact mul_nonneg (Real.rpow_nonneg hh.le _) (by positivity)
  have pg (w z) : 0 ≤ g w z := by unfold g zoomHeight height; exact mul_nonneg (Real.rpow_nonneg hh.le _) (by positivity)
  have choice (w z) : I w z ≤ max (f w z) (g w z) := by
    rcases side with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  have pγ := (one_div_pos.mpr (zero_lt_one.trans ha)).trans_le hg
  have ir : Integrable (Function.uncurry R) (P.prod slab) :=
    intensityIntegrable (zoomHeightMeasurable pu _ _ _ _) (zoomHeightMeasurable pv _ _ _ _)
      pf pg hb ha pγ hg'
  obtain ⟨md,id,pd⟩ := decayWeight (P := P) ha (startMeas path k h l x)
  have bound : ∀ᵐ w ∂P, P[slabIntegral R | F t] w ≤ (∫ z, M z ∂slab) * D w := by
    refine clockMajorant md id iM ir ?_
    filter_upwards [ax,ir.prod_left_ae,(Measure.quasiMeasurePreserving_fst
      (ν := (volume : Measure ℝ))).ae (show ∀ᵐ r ∂slabTime, r ∈ Icc 0 1 from
        ae_restrict_mem measurableSet_Icc)] with z e j zr
    intro S hs
    let J := (active I γ b z).indicator (fun _ => (1:ℝ))
    have mi : Measurable (fun w => I w z) :=
      (zoomHeightMeasurable path.predictable h k l x).comp (measurable_id.prodMk measurable_const)
    have ij : Integrable J P := (integrable_const _).indicator (measurableSet_le mi measurable_const)
    have C : 0 ≤ envelope K z := mul_nonneg pk.le (heatKernel_nonneg _ _)
    have test : (∫ w in S, R w z ∂P) ≤ envelope K z * ∫ w in S, J w ∂P := by
      rw [← integral_const_mul]
      refine integral_mono j.integrableOn (ij.const_mul _).integrableOn fun w => ?_
      simpa only [J,active,indicator_apply,mem_ofPred_eq] using
        cappedClock (pf w) (pg w) (choice w) hb ha pγ hg' zr
    refine test.trans ?_
    rw [← setIntegral_condExp (F.le t) ij hs,← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae (integrable_condExp.const_mul _).integrableOn
      (id.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae e] with w ew
    have h := ew.trans (mul_le_mul_of_nonneg_left (descentTransfer (N w) ha zr z.2) pA.le)
    refine (mul_le_mul_of_nonneg_left h C).trans_eq ?_
    change K * heatKernel 4 z.2 * (A * ((401:ℝ)^(10*α) * Real.exp (10*α*z.2^2/798) *
      D w)) = M z * D w
    unfold M tiltedKernel
    ring
  exact bound.mono fun w e => e.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (pd w))

theorem window_decay (ha : 1 < j.order) (ha' : j.order ≤ 2)
    (hg : 1/j.order ≤ γ) (hg' : γ < 1) (hb : 0 < b)
    (low : WindowLow.{w} j γ b) :
    ∃ C : ℝ, 0 < C ∧ EveryWindow.{w} j γ b ρ Φ (fun r => 0 ≤ r.clock ∧
      r.clock ≤ C * (1 + heatMoment r.left 1)^(-10*j.order) ∧
      r.clock ≤ C * (1 + heatMoment r.right 1)^(-10*j.order)) := by
  obtain ⟨A,pA,applyA⟩ := low
  refine ⟨clockCost j.order γ b A,clockCost_pos _ _ hb pA,?_⟩
  intro S mS Q iQ G rc cp μ ν X Y u v c h hh hu l hl x
  obtain ⟨px,py⟩ := coupled_paths c
  obtain ⟨ax,ay⟩ := applyA c h hh hu l hl x
  have cx := low_decay px px.predictable py.predictable ha ha' hg hg' hb hh pA ax (Or.inl rfl)
  have cy := low_decay py px.predictable py.predictable ha ha' hg hg' hb hh pA ay (Or.inr rfl)
  have hγ := (one_div_pos.mpr (zero_lt_one.trans ha)).trans_le hg
  have pos := residualClockBound (P := Q) px.predictable py.predictable hb ha hγ hg'
    hh (SHEClosed.Joint.scaling j.order γ) l x 0
  filter_upwards [pos,cx,cy] with w pw xw yw
  exact ⟨pw.1,xw,yw⟩

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.LowAt
#print axioms CriticalGeometry.DF5.LowAt
#check @CriticalGeometry.DF5.WindowLow
#print axioms CriticalGeometry.DF5.WindowLow
#check @CriticalGeometry.DF5.clockCost
#print axioms CriticalGeometry.DF5.clockCost
#check @CriticalGeometry.DF5.clockCost_pos
#print axioms CriticalGeometry.DF5.clockCost_pos
#check @CriticalGeometry.DF5.low_decay
#print axioms CriticalGeometry.DF5.low_decay
#check @CriticalGeometry.DF5.window_decay
#print axioms CriticalGeometry.DF5.window_decay
