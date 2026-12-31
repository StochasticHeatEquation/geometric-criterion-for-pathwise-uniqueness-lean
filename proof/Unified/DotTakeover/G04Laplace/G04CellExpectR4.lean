import Unified.DotTakeover.G04Laplace.G04CellReadR4
import Unified.DotTakeover.G04FrozenR24
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Weights
open ArcTest SourceR2

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {V : Paths.Process Ω}
    {s t T : ℝ≥0} {A : Set Ω} {α ε B : ℝ} {σ : Ω → WithTop ℝ≥0}
    {v : Paths.Field Ω} {J : Ω → List Hit} {b : Branch} {W : Iterate.Family} {μ : Iterate.Space}

def cellEndpoint (V : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (T q : ℝ≥0)
    (A : Set Ω) (R : ℝ) (f : ℝ →ᵇ ℝ) : Ω → ℝ≥0∞ :=
  A.indicator (fun ω => ENNReal.ofReal (Real.exp
    (-weightedPair R f (Lock.hold V σ T q ω) (min q (endTime T σ ω)))))

theorem cellEndpoint_meas (ha : Adapted F V) (hc : ∀ᵐ ω ∂P, IsCadlag (fun a => V a ω))
    (hs : IsStoppingTime F σ) (hA : MeasurableSet[F s] A) (q : ℝ≥0) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (cellEndpoint V σ T q A R f) := by
  have ht := (Lock.time_meas hs q T).mono (F.le q) le_rfl
  have hhold := ((Lock.adapted hs ha hc T) q).mono (F.le q) le_rfl
  have hmap : Measurable (fun ω => (min q (endTime T σ ω),Lock.hold V σ T q ω)) :=
    ht.prodMk hhold
  have hp : Measurable (fun ω => weightedPair R f (Lock.hold V σ T q ω) (min q (endTime T σ ω))) := by
    change Measurable (fun ω => (fun p : ℝ≥0 × Iterate.Space => weightedPair R f p.2 p.1)
      (min q (endTime T σ ω),Lock.hold V σ T q ω))
    exact @Measurable.comp _ _ _ _ _ _ (fun p : ℝ≥0 × Iterate.Space => weightedPair R f p.2 p.1)
      (fun ω => (min q (endTime T σ ω),Lock.hold V σ T q ω)) (weightedPair_joint R f) hmap
  exact hp.neg.exp.ennreal_ofReal.indicator (F.le s _ hA)

def occCell (α : ℝ) (v : Paths.Field Ω) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (g : Ω × (ℝ × ℝ) → ℝ≥0∞) (ω : Ω) :=
  ∫⁻ p, g (ω,p) ∂occ α v σ T ω

theorem occCell_meas (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    {g : Ω × (ℝ × ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (occCell α v σ T g) := occ_lintegral_meas hv hs g hg

theorem cellDrift_le (R : ℝ) (f : ℝ →ᵇ ℝ) (z : Ω × (ℝ × ℝ)) :
    cellDrift V s t A R f z ≤ ENNReal.ofReal ‖f‖ := by
  unfold cellDrift
  exact (mul_le_mul' (cellWeight_le_one V s t A R f z)
    (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Mild.heat_bound f _ _)))).trans_eq (one_mul _)

theorem cellDrift_total_le (hb : ∀ᵐ ω ∂P, occ α v σ T ω univ ≤ ENNReal.ofReal B)
    (R : ℝ) (f : ℝ →ᵇ ℝ) :
    (∫⁻ ω, occCell α v σ T (cellDrift V s t A R f) ω ∂P) ≤
      ENNReal.ofReal ‖f‖ * ENNReal.ofReal B := by
  calc
    _ ≤ ∫⁻ _ω, ENNReal.ofReal ‖f‖ * ENNReal.ofReal B ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hb] with ω hω
      unfold occCell
      refine (lintegral_mono (g:=fun _ => ENNReal.ofReal ‖f‖) (fun p => cellDrift_le R f (ω,p))).trans ?_
      rw [lintegral_const]
      exact mul_le_mul' le_rfl hω
    _ = _ := by simp

theorem occCell_comp_split (ha : Adapted F V) (hv : Paths.PredictableField F.predictable v)
    (hs : IsStoppingTime F σ) (hA : MeasurableSet[F s] A) (he : 0 < ε)
    (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (b.drift ε)*(∫⁻ ω,occCell α v σ T (cellDrift V s t A R f) ω ∂P) =
      (∫⁻ ω,occCell α v σ T (cellComp b ε V s t A R f) ω ∂P) +
      (∫⁻ ω,occCell α v σ T (cellSymbol b ε V s t A R f) ω ∂P) := by
  have hm := cellComp_meas (t:=t) ha hA b he R f
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (occCell_meas (α:=α) (T:=T) hv hs hm)]
  apply lintegral_congr
  intro ω
  unfold occCell
  have hmω : Measurable (fun p : ℝ × ℝ => cellComp b ε V s t A R f (ω,p)) :=
    hm.comp measurable_prodMk_left
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left hmω]
  exact lintegral_congr fun p => cellComp_split b he R f hf (ω,p)

/-- Conditional mean generator identity for actual stopped arcs and exact
physical marks. The actual compensation premise is separately proved from
EvolutionOn and the original driver, not inserted in the final theorem. -/
theorem stopped_cell_expectation_core (hw : GlobalLaw α (b.drift ε) W)
    (he : 0 < ε) (ha : Adapted F V) (hc : ∀ᵐ ω ∂P, IsCadlag (fun a => V a ω))
    (hv : Paths.PredictableField F.predictable v) (hs : IsStoppingTime F σ)
    (hcap : ∀ᵐ ω ∂P, occ α v σ T ω univ ≤ ENNReal.ofReal B)
    (hreal : ∀ᵐ ω ∂P, Interlaced W (fun a => v a ω) (fun a => V a ω)
      (endTime T σ ω) 0 μ (J ω))
    (hst : s ≤ t) (hA : MeasurableSet[F s] A)
    (hAlive : ∀ᵐ ω ∂P, ω ∈ A → s ≤ endTime T σ ω)
    (R : ℝ) (hR : (t:ℝ) < R) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hpay : (∫⁻ ω, generalPay (cellMark V s t A R f) ω (J ω) ∂P) =
      ∫⁻ ω, occCell α v σ T (cellComp b ε V s t A R f) ω ∂P) :
    (∫⁻ ω, cellEndpoint V σ T t A R f ω ∂P) =
      (∫⁻ ω, cellEndpoint V σ T s A R f ω ∂P) +
      (∫⁻ ω, occCell α v σ T (cellSymbol b ε V s t A R f) ω ∂P) := by
  classical
  have hp : ∀ᵐ ω ∂P, cellEndpoint V σ T t A R f ω +
      generalPay (cellMark V s t A R f) ω (J ω) =
        cellEndpoint V σ T s A R f ω +
        ENNReal.ofReal (b.drift ε) * occCell α v σ T (cellDrift V s t A R f) ω := by
    filter_upwards [hc,hcap,hreal,hAlive] with ω hcad hclock hpath hal
    have hmarks (i : Hit) (hi : i ∈ J ω) : 0 ≤ i.s ∧ 0 ≤ i.z :=
      ⟨(hpath.marks i hi).1.1.le,(hpath.marks i hi).2⟩
    let : IsFiniteMeasure (occ α v σ T ω) := ⟨hclock.trans_lt ENNReal.ofReal_lt_top⟩
    have hmark := cellMark_pay (s:=s) (t:=t) (A:=A) R f hf hcad (J ω) hmarks
    have hdrift := cellDrift_read (s:=s) (t:=t) (A:=A) (α:=α) (v:=v) (σ:=σ) (T:=T) R f hf hcad
    change occCell α v σ T (cellDrift V s t A R f) ω = _ at hdrift
    rw [hmark,hdrift]
    by_cases h : ω ∈ A
    · unfold cellEndpoint
      simp only [indicator_of_mem h,Lock.hold,min_eq_left (hal h)] 
      have hfin : fuel α (fun a => v a ω) (slab 0 (endTime T σ ω)) < ∞ := by
        rw [← Measure.restrict_apply_univ,← occ_fuel]
        exact hclock.trans_lt ENNReal.ofReal_lt_top
      have hcell := hpath.weighted_cell_exponential hw hR hfin f hf hcad (hal h) hst
      rw [← occ_fuel] at hcell
      change _ = _ + b.drift ε * physicalCell V s t R f (occ α v σ T ω) ω -
        cellLoss V s t R f ω (J ω) at hcell
      rw [← ENNReal.ofReal_mul (b.drift_nonneg he),
        ← ENNReal.ofReal_add (Real.exp_pos _).le (cellLoss_nonneg R f hf _ (fun i hi => (hmarks i hi).2)),
        ← ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (b.drift_nonneg he)
          (physicalCell_nonneg R f hf _ _))]
      congr 1
      linarith only [hcell]
    · simp [cellEndpoint,indicator_of_notMem h]
  have hY (q : ℝ≥0) := cellEndpoint_meas (P:=P) (T:=T) ha hc hs hA q R f
  have hD := occCell_meas (α:=α) (T:=T) hv hs (cellDrift_meas (t:=t) ha hA R f)
  have h := lintegral_congr_ae hp
  rw [lintegral_add_left (hY t),lintegral_add_left (hY s),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hpay,
    occCell_comp_split (α:=α) (T:=T) (t:=t) (b:=b) ha hv hs hA he R f hf] at h
  have hcompfin : (∫⁻ ω, occCell α v σ T (cellComp b ε V s t A R f) ω ∂P) ≠ ∞ := by
    have hspl := occCell_comp_split (P:=P) (α:=α) (T:=T) (t:=t) (b:=b) ha hv hs hA he R f hf
    have hfin : ENNReal.ofReal (b.drift ε)*(∫⁻ ω,occCell α v σ T (cellDrift V s t A R f) ω ∂P) ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (cellDrift_total_le (V:=V) (s:=s) (t:=t) (A:=A) hcap R f))
    apply ne_top_of_le_ne_top hfin
    rw [hspl]
    exact le_add_of_nonneg_right zero_le
  apply ENNReal.add_right_inj hcompfin |>.mp
  convert h using 1 <;> ac_rfl

end G04.Dual.Weights
#print axioms G04.Dual.Weights.cellEndpoint_meas
#print axioms G04.Dual.Weights.cellDrift_total_le
#print axioms G04.Dual.Weights.occCell_comp_split
#print axioms G04.Dual.Weights.stopped_cell_expectation_core
