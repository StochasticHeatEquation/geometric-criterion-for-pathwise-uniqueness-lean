import Unified.Paths
import SheTheorem.PredictableRead
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Covering.OneDim

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Unified TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace SHEUnified.Group22.PathReader

/-! A reader defined even on bad trajectories. Every time sample is taken
strictly before the observation time. No completion, limiting law or
choice of a predictable version enters the definition. -/

abbrev FM := FiniteMeasure ℝ
abbrev Trajectory := ℝ≥0 → FM

/-- A translated measure, keeping the observation point as a variable. -/
def translate (μ : FM) (x : ℝ) : Measure ℝ :=
  (μ : Measure ℝ).map (fun u => u - x)

theorem translate_measurable : Measurable (Function.uncurry translate) := by
  let K : Kernel (FM × ℝ) ℝ :=
    ⟨fun p => p.1.toMeasure, measurable_subtypeVal.comp measurable_fst⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h : MeasurableSet {z : (FM × ℝ) × ℝ | z.2 - z.1.2 ∈ s} :=
    (measurable_snd.sub (measurable_snd.comp measurable_fst)) hs
  have a := Kernel.measurable_kernel_prodMk_left_of_finite (κ := K) h
    (fun p => inferInstanceAs (IsFiniteMeasure (p.1 : Measure ℝ)))
  convert a using 1
  funext p
  exact Measure.map_apply (show Measurable (fun u : ℝ => u - p.2) by fun_prop) hs

private def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private def test (n j : ℕ) : ℝ →ᵇ ℝ≥0 :=
  (isClosed_Icc (a := (0:ℝ)) (b := step n)).apprSeq j

/-- Continuous probes first take the weak left limit. Only then pass to
the indicator of the closed interval, retaining all endpoint mass. -/
def cellRead (n : ℕ) (u : ℕ → FM) (x : ℝ) : ℝ≥0∞ :=
  liminf (fun j => liminf (fun k =>
    ∫⁻ z, (test n j z : ℝ≥0∞) ∂translate (u k) x) atTop) atTop

theorem cellRead_measurable (n : ℕ) : Measurable (Function.uncurry (cellRead n)) := by
  unfold Function.uncurry cellRead
  refine Measurable.liminf fun j => Measurable.liminf fun k => ?_
  have h : Measurable (fun z : ℝ => (test n j z : ℝ≥0∞)) := by fun_prop
  have m : Measurable (fun p : (ℕ → FM) × ℝ => (p.1 k, p.2)) :=
    ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
  exact (Measure.measurable_lintegral h).comp (translate_measurable.comp m)

theorem cellRead_limit {u : ℕ → FM} {μ : FM} (hu : Tendsto u atTop (𝓝 μ))
    (n : ℕ) (x : ℝ) :
    cellRead n u x = (μ : Measure ℝ) (Icc x (x + step n)) := by
  have e (ν : FM) (j : ℕ) : (∫⁻ z, (test n j z : ℝ≥0∞) ∂translate ν x) =
      ∫⁻ y, (test n j (y-x) : ℝ≥0∞) ∂(ν : Measure ℝ) := by
    exact lintegral_map (by fun_prop) (by fun_prop)
  have a (j : ℕ) : liminf (fun k => ∫⁻ z, (test n j z : ℝ≥0∞) ∂translate (u k) x) atTop =
      ∫⁻ z, (test n j z : ℝ≥0∞) ∂translate μ x := by
    simp_rw [e]
    exact (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hu
      ((test n j).compContinuous ⟨fun y => y-x,by fun_prop⟩)).liminf_eq
  have : IsFiniteMeasure (translate μ x) := by unfold translate; infer_instance
  have b : liminf (fun j => ∫⁻ z, (test n j z : ℝ≥0∞) ∂translate μ x) atTop =
      translate μ x (Icc 0 (step n)) :=
    (HasOuterApproxClosed.tendsto_lintegral_apprSeq isClosed_Icc (translate μ x)).liminf_eq
  unfold cellRead
  simp_rw [a]
  rw [b,translate,Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext y
  simp [add_comm]

def reader (u : ℕ → FM) (x : ℝ) : ℝ≥0 :=
  (liminf (fun n => cellRead n u x / ENNReal.ofReal (step n)) atTop).toNNReal

theorem reader_measurable : Measurable (Function.uncurry reader) := by
  unfold Function.uncurry reader
  exact (Measurable.liminf (fun n =>
    (cellRead_measurable n).div measurable_const)).ennreal_toNNReal

theorem reader_rn {u : ℕ → FM} {μ : FM} (hu : Tendsto u atTop (𝓝 μ)) :
    (fun y => (reader u y : ℝ≥0∞)) =ᵐ[volume] (μ : Measure ℝ).rnDeriv volume := by
  have hd := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_rnDeriv
    (μ : Measure ℝ)
  filter_upwards [hd, Measure.rnDeriv_ne_top (μ : Measure ℝ) volume] with x hx hf
  have hs : Tendsto (fun n => x + step n) atTop (𝓝[>] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [step] using
      (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => lt_add_of_pos_right x (show 0 < step n by unfold step; positivity)⟩
  have h := hx.comp ((Real.tendsto_Icc_vitaliFamily_right x).comp hs)
  simp only [Function.comp_def,Real.volume_Icc,add_sub_cancel_left] at h
  unfold reader
  simp_rw [cellRead_limit hu]
  rw [h.liminf_eq, ENNReal.coe_toNNReal hf]

theorem reader_density {u : ℕ → FM} {μ : FM} (hu : Tendsto u atTop (𝓝 μ))
    (ha : (μ : Measure ℝ) ≪ volume) :
    (μ : Measure ℝ) = Paths.densityMeasure (reader u) :=
  ((μ : Measure ℝ).withDensity_rnDeriv_eq volume ha).symm.trans
    (withDensity_congr_ae (reader_rn hu).symm)

private def window (k n : ℕ) (s : ℝ≥0) : Prop :=
  denseSeq ℝ n ∈ Ioo ((s : ℝ) - step k) (s : ℝ)

private theorem chooseIndex (k : ℕ) (s : ℝ≥0) : ∃ n, window k n s :=
  (denseRange_denseSeq ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (sub_lt_self _ (show 0 < step k by unfold step; positivity)))

open scoped Classical in
def previous (s : ℝ≥0) (k : ℕ) : ℝ :=
  denseSeq ℝ (Nat.find (chooseIndex k s))

def samples (s : ℝ≥0) (w : Trajectory) (k : ℕ) : FM :=
  if (previous s k).toNNReal < s then w (previous s k).toNNReal else 0

theorem samples_measurable {B : Type*} [MeasurableSpace B]
    {t : B → ℝ≥0} {w : B → Trajectory} (ht : Measurable t)
    (hw : ∀ q : ℝ≥0, Measurable (fun b => if q < t b then w b q else (0 : FM))) :
    Measurable (fun b => samples (t b) (w b)) := by
  classical
  apply measurable_pi_iff.mpr
  intro k
  have p (n : ℕ) : MeasurableSet {b | window k n (t b)} := by
    have a := NNReal.continuous_coe.measurable.comp ht
    exact (measurableSet_lt (a.sub measurable_const) measurable_const).inter
      (measurableSet_lt measurable_const a)
  exact Measurable.find
    (f := fun n b => if (denseSeq ℝ n).toNNReal < t b
      then w b (denseSeq ℝ n).toNNReal else (0 : FM))
    (p := fun n b => window k n (t b)) (fun _ => hw _) p (fun b => chooseIndex k (t b))

theorem samples_limit {s : ℝ≥0} {w : Trajectory} (hs : 0 < s) (hc : IsCadlag w) :
    Tendsto (samples s w) atTop (𝓝 (Function.leftLim w s)) := by
  classical
  have h (k : ℕ) : previous s k ∈ Ioo ((s : ℝ) - step k) (s : ℝ) :=
    Nat.find_spec (chooseIndex k s)
  have hl : Tendsto (fun k => (s : ℝ) - step k) atTop (𝓝 (s : ℝ)) := by
    simpa [step] using (tendsto_const_nhds (x := (s:ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hr := tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => (h k).1.le) (fun k => (h k).2.le)
  have hp (k : ℕ) : (previous s k).toNNReal < s := by
    simpa using (Real.toNNReal_lt_toNNReal_iff (NNReal.coe_pos.mpr hs)).mpr (h k).2
  have hn : Tendsto (fun k => (previous s k).toNNReal) atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [Function.comp_def] using
      (continuous_real_toNNReal.tendsto _).comp hr, .of_forall hp⟩
  exact ((hc.tendsto_nhdsLT_leftLim _).comp hn).congr'
    (.of_forall fun k => (ite_eq_left (hp k)).symm)

/-- The same cylinder-measurable map works on every probability space. -/
def fromPath (s : ℝ≥0) (w : Trajectory) (x : ℝ) : ℝ≥0 := reader (samples s w) x

theorem fromPath_measurable : Measurable
    (fun p : (ℝ≥0 × Trajectory) × ℝ => fromPath p.1.1 p.1.2 p.2) := by
  have h : Measurable (fun p : ℝ≥0 × Trajectory => samples p.1 p.2) :=
    samples_measurable (w := fun p => p.2) measurable_fst (fun q =>
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        ((measurable_pi_apply q).comp measurable_snd) measurable_const)
  have hh := reader_measurable.comp (h.prodMap (measurable_id (α := ℝ)))
  simpa only [Function.comp_def,Function.uncurry,Prod.map_apply',id_eq,fromPath] using hh

theorem fromPath_congr {w v : Trajectory} {s : ℝ≥0}
    (h : ∀ q < s, w q = v q) : fromPath s w = fromPath s v := by
  have e : samples s w = samples s v := by
    funext n
    unfold samples
    split
    · exact h _ ‹_›
    · rfl
  exact congrArg reader e

variable {Ω : Type*}
def leftDensity (X : Paths.Process Ω) : Paths.Field Ω :=
  fun s ω => fromPath s (fun q => X q ω)

variable [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω}

theorem predictable (ha : Adapted F X) :
    Paths.PredictableField F.predictable (leftDensity X) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h : Measurable (fun z : ℝ≥0 × Ω => samples z.1 (fun q => X q z.2)) := by
    apply samples_measurable (w := fun z q => X q z.2)
      (SheTheorem.Picard.predictable_time (F := F))
    intro q s hs
    by_cases h : (0 : FM) ∈ s
    · convert (measurableSet_predictable_Ioi_prod (𝓕 := F) (i := q)
        ((ha q) hs.compl)).compl using 1
      ext z
      by_cases hq : q < z.1 <;> simp [h,hq]
    · convert measurableSet_predictable_Ioi_prod (𝓕 := F) (i := q) ((ha q) hs) using 1
      ext z
      by_cases hq : q < z.1 <;> simp [h,hq]
  have hh := reader_measurable.comp (h.prodMap (measurable_id (α := ℝ)))
  simpa only [Paths.PredictableField,Function.comp_def,Function.uncurry,Prod.map_apply',
    id_eq,leftDensity,fromPath] using hh

abbrev time : Measure ℝ := volume.restrict (Ioi (0:ℝ))

/-- Left differentiation is pathwise, before using absolute continuity. -/
theorem left_rn [IsProbabilityMeasure P] (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    ∀ᵐ z ∂P.prod time,
      (fun y => (leftDensity X z.2.toNNReal z.1 y : ℝ≥0∞)) =ᵐ[volume]
        (Function.leftLim (fun t => X t z.1) z.2.toNNReal).toMeasure.rnDeriv volume := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hc,
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioi (a:=(0:ℝ))))]
      with z hw ht
  exact reader_rn (samples_limit (Real.toNNReal_pos.mpr ht) hw)

/-- The reader does not use the filtration. The same field is predictable
for every filtration for which X is adapted, even before completion. -/
theorem predictable_density_from_path [IsProbabilityMeasure P]
    (ha : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hac : ∀ᵐ z ∂P.prod time,
      (Function.leftLim (fun t => X t z.1) z.2.toNNReal).toMeasure ≪ volume) :
    Paths.PredictableField F.predictable (leftDensity X) ∧
      Paths.RepresentsLeft P X (leftDensity X) ∧
      ∀ G : Filtration ℝ≥0 m, Adapted G X → Paths.PredictableField G.predictable (leftDensity X) := by
  refine ⟨predictable ha, ?_, fun G h => predictable h⟩
  filter_upwards [hac, left_rn hc] with z hz hr
  exact (Measure.withDensity_rnDeriv_eq _ _ hz).symm.trans (withDensity_congr_ae hr.symm)

/-- Ordinary space-time measurability, used to pass from sectionwise
equality of two representatives to a single product a.e. assertion. -/
theorem joint (ha : Adapted F X) :
    Measurable (fun z : (Ω × ℝ) × ℝ => leftDensity X z.1.2.toNNReal z.1.1 z.2) := by
  have hw : Measurable (fun ω => (fun t => X t ω : Trajectory)) :=
    measurable_pi_iff.mpr (fun t => (ha t).mono (F.le t) le_rfl)
  have ht : Measurable (fun z : Ω × ℝ => (z.2.toNNReal, fun t => X t z.1)) :=
    (measurable_real_toNNReal.comp measurable_snd).prodMk (hw.comp measurable_fst)
  have h := fromPath_measurable.comp (ht.prodMap (measurable_id (α := ℝ)))
  simpa only [Function.comp_def,Prod.map_apply',id_eq,leftDensity] using h

theorem product_unique {u v : Paths.Field Ω}
    (mu : Measurable (fun z : (Ω × ℝ) × ℝ => u z.1.2.toNNReal z.1.1 z.2))
    (mv : Measurable (fun z : (Ω × ℝ) × ℝ => v z.1.2.toNNReal z.1.1 z.2))
    (hu : Paths.RepresentsLeft P X u) (hv : Paths.RepresentsLeft P X v) :
    ∀ᵐ z ∂(P.prod time).prod (volume : Measure ℝ),
      u z.1.2.toNNReal z.1.1 z.2 = v z.1.2.toNNReal z.1.1 z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun mu mv)).mpr
  filter_upwards [hu,hv] with z a b
  have mu' : Measurable (fun y => (u z.2.toNNReal z.1 y : ℝ≥0∞)) :=
    (mu.comp (measurable_prodMk_left (x := z))).coe_nnreal_ennreal
  have mv' : Measurable (fun y => (v z.2.toNNReal z.1 y : ℝ≥0∞)) :=
    (mv.comp (measurable_prodMk_left (x := z))).coe_nnreal_ennreal
  have h := (withDensity_eq_iff_of_sigmaFinite mu'.aemeasurable mv'.aemeasurable).mp
    (a.symm.trans b)
  filter_upwards [h] with y hy using ENNReal.coe_injective hy

theorem left_density_product [IsProbabilityMeasure P]
    (ha : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hac : ∀ᵐ z ∂P.prod time,
      (Function.leftLim (fun t => X t z.1) z.2.toNNReal).toMeasure ≪ volume)
    {v : Paths.Field Ω}
    (mv : Measurable (fun z : (Ω × ℝ) × ℝ => v z.1.2.toNNReal z.1.1 z.2))
    (hv : Paths.RepresentsLeft P X v) :
    ∀ᵐ z ∂(P.prod time).prod (volume : Measure ℝ),
      leftDensity X z.1.2.toNNReal z.1.1 z.2 = v z.1.2.toNNReal z.1.1 z.2 :=
  product_unique (joint ha) mv (predictable_density_from_path ha hc hac).2.1 hv

end SHEUnified.Group22.PathReader
