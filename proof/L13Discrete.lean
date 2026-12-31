import L13Convergence

/- For fixed rank all data live over the same W. The only order inputs
   refer to starts, source increments, and deterministic heat steps.
   Separate, single-domain consistency conditions handle the two fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology
namespace OrderChain.Discrete
open OrderChain.Smooth (Frame)
open OrderChain.Rank (H)
open OrderChain.Stability (HeatSteps Consistency convergence trial)
set_option maxHeartbeats 650000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : SheTheorem.WhiteNoise P F} {R : Frame}

structure Mesh (P : Measure Ω) where
  horizon : ℝ
  time : ℕ → ℕ → ℝ
  step : ℕ → ℝ
  N : ℕ → ℕ
  grid : Rank.Grid horizon time step
  mono : ∀ n j, j < N n → time n j ≤ time n (j+1)
  b : Grid.Coefficient Ω
  L : ℝ
  nonneg : 0 ≤ L
  bound : ∀ᵐ ω ∂P, ∀ n j y, |b ω n j y| ≤ L
  meas : ∀ᵐ ω ∂P, ∀ n j, Measurable (b ω n j)

structure Evolution (R : Frame) (W : SheTheorem.WhiteNoise P F) (q : Mesh P) where
  S : HeatSteps
  a : Ω → Rank.Input
  x : Ω → H
  field : ℕ → ℕ → Ω → H
  value : Ω → H
  estimate : Consistency R W q.time q.b S a x field q.N value

variable {q : Mesh P}

structure DataOrder (U V : Evolution R W q) : Prop where
  start : ∀ᵐ ω ∂P, 0 ≤ U.x ω ∧ U.x ω ≤ V.x ω
  source : ∀ᵐ ω ∂P, ∀ n j, 0 ≤ U.a ω n j ∧ U.a ω n j ≤ V.a ω n j
  heat : ∀ n j, Rank.Preserves (U.S n j) (V.S n j)

theorem same_W {U V : Evolution R W q} (h : DataOrder U V) :
    ∀ᵐ ω ∂P, 0 ≤ U.value ω ∧ U.value ω ≤ V.value ω := by
  apply Rank.limit_order
    (convergence q.grid q.mono q.nonneg q.bound q.meas U.estimate)
    (convergence q.grid q.mono q.nonneg q.bound q.meas V.estimate)
  have ho := Grid.eventual R W q.grid q.nonneg q.bound q.meas
    (A:=fun n j => ⇑(U.S n j)) (B:=fun n j => ⇑(V.S n j))
    h.heat h.source h.start
  filter_upwards [ho] with ω hw
  exact hw.mono fun n hn => hn (q.N n)

/-- Localization or approximation by densities is done separately on each
    domain. All levels use the same W. -/
theorem field_limit {q : ℕ → Mesh P} {U V : ∀ n, Evolution R W (q n)}
    (h : ∀ n, DataOrder (U n) (V n)) {u v : Ω → H}
    (hu : TendstoInMeasure P (fun n => (U n).value) atTop u)
    (hv : TendstoInMeasure P (fun n => (V n).value) atTop v) :
    ∀ᵐ ω ∂P, 0 ≤ u ω ∧ u ω ≤ v ω := by
  apply Rank.limit_order hu hv
  filter_upwards [ae_all_iff.mpr fun n => same_W (h n)] with ω hw
  exact Eventually.of_forall hw

def pairing (f : ℝ → ℝ) (u : H) : ℝ := ∫ y, f y * u y

lemma pairing_order {u v : H} {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hp : ∀ y, 0 ≤ f y) (hu : 0 ≤ u) (hv : u ≤ v) :
    0 ≤ pairing f u ∧ pairing f u ≤ pairing f v := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [(Lp.coeFn_le _ _).mpr hu,Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with y hy hz
    rw [hz,Pi.zero_apply] at hy
    exact mul_nonneg (hp y) hy
  apply integral_mono_ae (hf.integrable_mul (Lp.memLp u)) (hf.integrable_mul (Lp.memLp v))
  filter_upwards [(Lp.coeFn_le _ _).mpr hv] with y hy
  exact mul_le_mul_of_nonneg_left hy (hp y)

theorem read_limit {q : ℕ → Mesh P} {U V : ∀ n, Evolution R W (q n)}
    (h : ∀ n, DataOrder (U n) (V n)) {u v c d : Ω → ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 volume) (hp : ∀ y, 0 ≤ f y)
    (hc : ∀ᵐ ω ∂P, 0 ≤ c ω ∧ c ω ≤ d ω)
    (hu : TendstoInMeasure P (fun n ω => pairing f ((U n).value ω) + c ω) atTop u)
    (hv : TendstoInMeasure P (fun n ω => pairing f ((V n).value ω) + d ω) atTop v) :
    ∀ᵐ ω ∂P, 0 ≤ u ω ∧ u ω ≤ v ω := by
  obtain ⟨k,hk,hu'⟩ := hu.exists_seq_tendsto_ae
  obtain ⟨l,hl,hv'⟩ := (hv.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hu',hv',hc,ae_all_iff.mpr fun n => same_W (h n)] with ω hx hy hz hw
  have hu'' := hx.comp hl.tendsto_atTop
  refine ⟨ge_of_tendsto hu'' (Eventually.of_forall fun i => ?_),
    le_of_tendsto_of_tendsto hu'' hy (Eventually.of_forall fun i => ?_)⟩
  · obtain ⟨a,b⟩ := hw (k (l i))
    exact add_nonneg (pairing_order hf hp a b).1 hz.1
  obtain ⟨a,b⟩ := hw (k (l i))
  exact add_le_add (pairing_order hf hp a b).2 hz.2

end OrderChain.Discrete
#check OrderChain.Discrete.same_W
#print axioms OrderChain.Discrete.same_W
#print axioms OrderChain.Discrete.field_limit
#print axioms OrderChain.Discrete.read_limit
