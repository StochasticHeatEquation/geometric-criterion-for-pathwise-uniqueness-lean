import DM34Cap
import DM34Primitive

/-! One block of the predictable noise, including the physical width.
The upper endpoint of a deterministic time interval is null for the intensity. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}
open Unified.Theory11
variable {I : Finset ℤ} {L : Model I} {x : Theory11.State I}
    {Y : Ω → Theory11.Path I}

def spanCell (L : Model I) (i : I) := Ico (Theory11.cell L i) (Theory11.cell L i + L.l)
def ampAt (L : Model I) (i : I) (w : Theory11.Path I) (u : ℝ≥0) :=
  L.e i * L.b (pre w u i)

def block (L : Model I) (Y : Ω → Theory11.Path I) (i : I) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  (if 0 < s then ampAt L i (Y ω) s / L.l else 0) *
    (spanCell L i).indicator (fun _ => (1:ℝ)) y

variable (h : After L N (fun _ => 0) T K (fun _ => x) Y)
include h in
theorem block_meas (i : I) : Measurable (unmarked (block L Y i)) := by
  have hp := h.pred.mono (predictable_le_ambient F) le_rfl
  have hh : Measurable (fun p : Ω × ℝ≥0 × ℝ => pre (Y p.1) p.2.1 i) :=
    (measurable_pi_apply i).comp (hp.comp (measurable_snd.fst.prodMk measurable_fst))
  obtain ⟨C,hC⟩ := L.lip
  unfold unmarked block ampAt
  exact (Measurable.ite (measurableSet_lt measurable_const measurable_snd.fst)
    ((measurable_const.mul (hC.continuous.measurable.comp hh)).div_const _) measurable_const).mul
      ((measurable_const.indicator (show MeasurableSet (spanCell L i) from measurableSet_Ico)).comp
        measurable_snd.snd)

include h in
theorem gated_mem (size : ∃ G, Covers P Y 0 T G) {t : ℝ≥0} (ht : t ≤ T) (i : I)
    (S : Strip) : MemLp (unmarked (gateAt t (block L Y i))) 2 (P.prod S.area) := by
  have hm : Measurable (unmarked (gateAt t (block L Y i))) := by
    have mt : Measurable (fun z : Ω × ℝ≥0 × ℝ => (z.2.1 : ℝ)) := by fun_prop
    exact Measurable.ite (mt measurableSet_Ico) (block_meas h i) measurable_const
  obtain ⟨G,hG⟩ := size
  obtain ⟨B,hB⟩ := L.lip
  let c := L.e i * (B:ℝ) / L.l
  have hL := left_control (s := 0) (X := Y) (Y := 0)
    (ae_of_all P fun ω => ⟨h.paths ω, IsCadlag.const⟩) (le_refl T) i hG hG
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine ((hG.1.const_mul (c^2)).comp_fst S.area).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hL] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h0 := mul_nonneg (sq_nonneg c) hz.1
  by_cases hu : (z.2.1 : ℝ) ∈ Ico 0 (t:ℝ)
  · by_cases hv : 0 < z.2.1
    · by_cases hy : z.2.2 ∈ spanCell L i
      · have he := (hz.2.2 _ ⟨hv, (NNReal.coe_lt_coe.mp hu.2).le.trans ht⟩).2
        have hb := hB.dist_le_mul (pre (Y z.1) z.2.1 i) 0
        rw [L.zero,dist_zero_right,dist_zero_right] at hb
        have ha := pow_le_pow_left₀ (norm_nonneg _) hb 2
        rw [mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at ha
        simp only [unmarked,gateAt,Theory12.before,hu,ite_true,block,hv,
          indicator_of_mem hy,mul_one,ampAt]
        unfold c
        rw [div_pow,mul_pow,div_pow,mul_pow,div_mul_eq_mul_div,mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ha.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))) (sq_nonneg _)) (sq_nonneg _)
      · simpa [unmarked,gateAt,Theory12.before,hu,block,hy] using h0
    · simpa [unmarked,gateAt,Theory12.before,hu,block,hv] using h0
  · simpa [unmarked,gateAt,Theory12.before,hu] using h0

omit [IsProbabilityMeasure P] in
theorem stamp_eq {t : ℝ≥0} (ht : t ≤ T) (i : I) :
    stamped K (gateAt t (block L Y i)) =ᵐ[P.prod (intensity a)]
      Stable.stopped (fun _ => (t : WithTop ℝ≥0))
        (futureField L (fun _ => 0) T K i Y) := by
  let := clock_null
  have he : ∀ᵐ s ∂Theory11.clock, s ≠ t :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton t)
  have hq : ∀ᵐ p ∂intensity a, p.1 ≠ t :=
    Measure.quasiMeasurePreserving_fst.ae he
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hq] with z hz
  by_cases hv : 0 < z.2.1
  · by_cases hu : z.2.1 < t
    · have hh := hu.le.trans ht
      have mem : z ∈ untilSet (fun _ => (t : WithTop ℝ≥0)) := ⟨hv,WithTop.coe_le_coe.mpr hu.le⟩
      rw [Stable.stopped,Set.indicator_of_mem mem]
      have e : (z.2.1 : ℝ) ∈ Ico 0 (t:ℝ) := ⟨NNReal.coe_nonneg _,NNReal.coe_lt_coe.mpr hu⟩
      by_cases hy : z.2.2.1 ∈ spanCell L i <;> by_cases hr : z.2.2.2 ∈ Ioc (0:ℝ) K <;>
        simp only [spanCell] at hy <;>
        simp [stamped,gateAt,Theory12.before,e,block,hv,spanCell,ampAt,
          futureField,Theory11.noise,hh,hy,markCut,hr,div_mul_eq_mul_div]
    · have he' := lt_of_le_of_ne (le_of_not_gt hu) (Ne.symm hz)
      have mem : z ∉ untilSet (fun _ => (t : WithTop ℝ≥0)) := fun h =>
        he'.not_ge (WithTop.coe_le_coe.mp h.2)
      rw [Stable.stopped,Set.indicator_of_notMem mem]
      simp [stamped,gateAt,Theory12.before,hu]
  · simp [stamped,gateAt,Theory12.before,block,hv,Stable.stopped,untilSet,Set.indicator]

theorem res_meas {L : Model (sites n)} {v : Theory11.State (sites n)}
    {W : Ω → Theory11.Path (sites n)} (h : After L N (fun _ => 0) T K (fun _ => v) W)
    (j : sites n) : Measurable (fun z : ℝ × Ω => residualAt v (W z.2) z.1 j) := by
  have hp : Measurable (fun z : (ℝ × Ω) × ℝ =>
      (gen (sites n) (1/n) *ᵥ traj (W z.1.2) z.2) j) :=
    (gen_cont j).measurable.comp ((vector_meas h).comp
      (measurable_snd.real_toNNReal.prodMk measurable_fst.snd))
  have ht : Measurable (fun z : ℝ × Ω => traj (W z.2) z.1 j) :=
    (measurable_pi_apply j).comp ((vector_meas h).comp
      (measurable_fst.real_toNNReal.prodMk measurable_snd))
  have hl : Measurable (fun z : (ℝ × Ω) × ℝ =>
      (Ioc 0 z.1.1).indicator (fun s : ℝ =>
        (gen (sites n) (1/n) *ᵥ traj (W z.1.2) s) j) z.2) :=
    Measurable.ite ((measurableSet_lt (measurable_const (a := (0:ℝ))) (measurable_snd (α := ℝ × Ω) (β := ℝ))).inter
      (measurableSet_le measurable_snd measurable_fst.fst)) hp measurable_const
  have hr : Measurable (fun z : (ℝ × Ω) × ℝ =>
      (Ioc z.1.1 0).indicator (fun s : ℝ =>
        (gen (sites n) (1/n) *ᵥ traj (W z.1.2) s) j) z.2) :=
    Measurable.ite ((measurableSet_lt measurable_fst.fst (measurable_snd (α := ℝ × Ω) (β := ℝ))).inter
      (measurableSet_le measurable_snd (measurable_const (a := (0:ℝ))))) hp measurable_const
  have e := ht.sub (measurable_const (a := v j) |>.add
    ((hl.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.sub
      (hr.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable))
  simp only [integral_indicator measurableSet_Ioc] at e
  exact e

end Unified.Laplace30.DualOrder.Mesh
