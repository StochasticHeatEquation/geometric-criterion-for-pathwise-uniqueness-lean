import G19TriangleSlope
import Unified.DotTakeover.RegDensity

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

/-- The exponents and the two truncations are exactly those in the ordered coupling. -/
def constants (ha : RootAux.Admissible a γ) : Range :=
  params ha.lower ha.upper ha.power ha.sub

def amp (ha : RootAux.Admissible a γ) (k : ℕ) (u v : Paths.Field Ω) : Paths.Field Ω :=
  (constants ha).stageField k u v

def Root (P : Measure Ω) (T : ℕ) (a : ℝ) (v : Paths.Field Ω) : ℝ≥0∞ :=
  ∫⁻ ω, accrued a v ω T ^ (1/a:ℝ) ∂P

def Energy (P : Measure Ω) (T : ℕ) (v : Paths.Field Ω) : ℝ≥0∞ :=
  ∫⁻ ω, fullNorm T v ω ∂P

def Mean (P : Measure Ω) (T : ℕ) (ν : FiniteMeasure ℝ) (v : Paths.Field Ω) : Prop :=
  ∀ᵐ z ∂Clock.spaceTime T, Integrable (fun ω => realField v ω z) P ∧
    (∫ ω, realField v ω z ∂P) = HeatStart.evolve ν z.1 z.2

/-- Only equality on the original time strip is imposed on the Hilbert representation. -/
def StripEq (P : Measure Ω) (T : ℕ) (ν : FiniteMeasure ℝ) (v : Paths.Field Ω)
    (N : ℝ≥0 → Ω → Conv.Space) : Prop :=
  ∀ᵐ ω ∂P, realField v ω =ᵐ[Clock.spaceTime T] ⇑(U T ν N ω)

structure MildAt (b : Driver P F a) (h : RootAux.Admissible a γ)
    (k T : ℕ) (ν : FiniteMeasure ℝ) (u v : Paths.Field Ω)
    (N : ℝ≥0 → Ω → Conv.Space) : Prop where
  stochastic : b.Integral Conv.basis T (Conv.integrand T 1 (amp h k u v)) N
  mild : StripEq P T ν v N

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_sum (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) :
    Paths.PredictableField F.predictable (u + v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hx : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => u z.1.1 z.1.2 z.2) := hu
  have hy : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
  exact hx.add hy

omit [F.IsRightContinuous] [F.IsComplete P] [IsProbabilityMeasure P] in
theorem pred_amp (h : RootAux.Admissible a γ) (k : ℕ)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) :
    Paths.PredictableField F.predictable (amp h k u v) :=
  (constants h).stage_pred k hu hv

omit [IsProbabilityMeasure P] in
theorem amp_growth (h : RootAux.Admissible a γ) (k T : ℕ) (u v : Paths.Field Ω) :
    Growth T P a γ (u + v) (amp h k u v) := by
  refine ae_of_all _ fun ω => ae_of_all _ fun z => ?_
  have ha := zero_lt_one.trans h.lower
  have hn : 0 ≤ a*γ := mul_nonneg ha.le h.pos.le
  have hc := (constants h).clock_envelope k z.2 (u z.1.toNNReal ω z.2) (v z.1.toNNReal ω z.2)
  rw [max_eq_left (NNReal.coe_nonneg _),max_eq_left (NNReal.coe_nonneg _),
    ← (constants h).stage_eq (u:=u) (v:=v) k z.1.toNNReal ω z.2] at hc
  have he := ENNReal.ofReal_le_ofReal hc
  change ENNReal.ofReal ((amp h k u v z.1.toNNReal ω z.2 : ℝ) ^ a) ≤
    ENNReal.ofReal (((u z.1.toNNReal ω z.2 : ℝ) + (v z.1.toNNReal ω z.2 : ℝ)) ^ (a*γ)) at he
  rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) ha.le,
    ← NNReal.coe_add,← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hn,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal] at he
  exact he

/-- Finiteness at a fixed stage follows from spatial support and the cap on z alone. -/
def capBudget (h : RootAux.Admissible a γ) (k T : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((constants h).slope k * (k:ℝ)) ^ a *
    Clock.spaceTime T (univ ×ˢ Icc (-(k:ℝ)) k)

theorem cap_finite (h : RootAux.Admissible a γ) (k T : ℕ) : capBudget h k T ≠ ∞ := by
  unfold capBudget
  rw [Clock.spaceTime,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Icc,Real.volume_Ioc]
  exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans h.lower).le
    ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)

theorem cap_clock (h : RootAux.Admissible a γ) (hk : 0 < k) (T : ℕ)
    (u v : Paths.Field Ω) (ω : Ω) :
    accrued a (amp h k u v) ω T ≤ capBudget h k T := by
  let r := constants h
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc (-(k:ℝ)) k
  have hs : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have ha := zero_lt_one.trans h.lower
  unfold accrued capBudget
  rw [← lintegral_indicator_const hs]
  apply lintegral_mono
  intro z
  let x := u z.1.toNNReal ω z.2
  let y := v z.1.toNNReal ω z.2
  by_cases hy : |z.2| ≤ (k:ℝ)
  · rw [indicator_of_mem (show z ∈ S from ⟨trivial, abs_le.mp hy⟩)]
    apply ENNReal.rpow_le_rpow _ ha.le
    have hb := (r.ordered_slope hk z.2 x (Nat.cast_nonneg k : (0:ℝ) ≤ k)).2
    rw [r.actual_zero,sub_zero,sub_zero] at hb
    have he : r.actual k z.2 x y ≤ r.actual k z.2 x k := by
      have hh := (r.ordered_slope hk z.2 x (min_le_right (max (y:ℝ) 0) (k:ℝ))).1
      have eq : r.actual k z.2 x (min (max (y:ℝ) 0) k) = r.actual k z.2 x y := by
        simp only [Range.actual,max_eq_left (show 0 ≤ min (max (y:ℝ) 0) (k:ℝ) from
          le_min (le_max_right ..) (Nat.cast_nonneg _)),min_eq_left (min_le_right _ _)]
      rw [eq] at hh
      exact sub_nonneg.mp hh
    have hi := ENNReal.ofReal_le_ofReal (he.trans hb)
    rw [← r.stage_eq (u:=u) (v:=v) k z.1.toNNReal ω z.2,ENNReal.ofReal_coe_nnreal] at hi
    exact hi
  · have hn : z ∉ S := fun h' => hy (abs_le.mpr h'.2)
    rw [indicator_of_notMem hn]
    simp [Clock.power,amp,Range.stageField,Range.actual,hy,ENNReal.zero_rpow_of_pos ha]

theorem root_finite (h : RootAux.Admissible a γ) (hk : 0 < k) (T : ℕ)
    (u v : Paths.Field Ω) : Root P T a (amp h k u v) ≠ ∞ := by
  have ha := zero_lt_one.trans h.lower
  apply ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.mpr ha).le (cap_finite h k T))
  exact (lintegral_mono (g:=fun _ => capBudget h k T ^ (1/a:ℝ))
    (fun ω => ENNReal.rpow_le_rpow (cap_clock h hk T u v ω) (one_div_pos.mpr ha).le)).trans (by simp)

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem triangular_strip_interpolation (h : RootAux.Admissible a γ) (k T : ℕ)
    (hu : Paths.PredictableField F.predictable u) (hv : Paths.PredictableField F.predictable v)
    (S : Set (ℝ × ℝ)) :
    (∫⁻ ω, partRoot T a (amp h k u v) S ω ∂P) ≤
      (∫⁻ ω, ∫⁻ z in S, ClockRoot.read (u + v) ω z ∂Clock.spaceTime T ∂P) ^
        RootAux.expL a γ * Energy P T (u + v) ^ RootAux.expH a γ := by
  have hp := pred_sum hu hv
  obtain ⟨hl,hh,he,_⟩ := RootAux.exponents h
  have hm : Measurable (fun ω => ∫⁻ z in S, ClockRoot.read (u + v) ω z ∂Clock.spaceTime T) :=
    (read_meas hp).lintegral_prod_right
  have hn : Measurable (fullNorm T (u + v)) :=
    ((accrued_past hp 2 T).mono (F.le T) le_rfl).pow_const (1/2:ℝ)
  refine le_trans ?_ (RootAux.prob_powers (P:=P) hm hn hl hh (he.le.trans h.sub.le))
  apply lintegral_mono_ae
  filter_upwards [growth_root (zero_lt_one.trans h.lower)
    (amp_growth (P:=P) h k T u v)] with ω hw
  have hr : Measurable (ClockRoot.read (u + v) ω) :=
    (read_meas hp).comp ((measurable_const (a:=ω)).prodMk measurable_id)
  have h2 : (∫⁻ z in univ, ClockRoot.read (u + v) ω z ^ (2:ℝ) ∂(Clock.spaceTime T).restrict S) ^
      (1/2:ℝ) ≤ fullNorm T (u + v) ω := by
    rw [Measure.restrict_univ]
    exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl) (by norm_num)
  have ht := RootAux.interpolate h ((Clock.spaceTime T).restrict S) univ hr
    (ae_restrict_of_ae (ae_restrict_of_ae hw)) h2
  rw [Measure.restrict_univ] at ht
  exact ht

end SHEUnified.TriHeat
end
