import Actual.Factor
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace

def through (t : ℝ≥0) (e : Space) : Sample :=
  fun s x => if s ≤ t then read e s x else 0

theorem through_value (t : ℝ≥0) (e : Space) :
    value (through t e) = {z : Plane | z.1.toNNReal ≤ t}.indicator (value (read e)) := by
  funext z
  by_cases h : z.1.toNNReal ≤ t <;> simp [through,value,h]

theorem through_valid (t : ℝ≥0) (e : Space) : Valid (through t e) := by
  have hm : MeasurableSet {z : Plane | z.1.toNNReal ≤ t} :=
    measurableSet_le (measurable_real_toNNReal.comp measurable_fst) measurable_const
  refine ⟨((valid e).borel.ite hm measurable_const),fun n => ?_,fun n => ?_⟩
  · rw [through_value]
    exact ((valid e).one n).indicator hm.nullMeasurableSet
  · rw [through_value]
    exact ((valid e).two n).indicator hm.nullMeasurableSet

def kept (t : ℝ≥0) (e : Space) : Space :=
  ⟨embed (through_valid t e),through t e,through_valid t e,rfl⟩

theorem kept_exact (t : ℝ≥0) (e : Space) (n : ℕ) :
    value (read (kept t e)) =ᵐ[Clock.spaceTime n]
      {z : Plane | z.1.toNNReal ≤ t}.indicator (value (read e)) := by
  rw [← through_value]
  exact (first (kept t e) n).symm.trans (((through_valid t e).one n).coeFn_toLp)

theorem stopped_field (hv : Paths.PredictableField F.predictable v) (t : ℝ≥0) :
    Measurable[(F t).prod inferInstance] (fun z : Ω × Plane =>
      {p : Plane | p.1.toNNReal ≤ t}.indicator (value (slices v z.1)) z.2) := by
  let : MeasurableSpace Ω := F t
  let p : ℝ → Iic t := fun s => ⟨min s.toNNReal t,min_le_right s.toNNReal t⟩
  have hp : Measurable p := (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hm : Measurable (fun z : Ω × Plane => v (p z.2.1).val z.1 z.2.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have hu : Measurable (fun z : (ℝ≥0 × Ω) × ℝ => v z.1.1 z.1.2 z.2) := hv
    exact hu.comp (((measurable_inclusion_predictable (𝓕:=F) (i:=t)).comp
      ((hp.comp (measurable_fst.comp measurable_snd)).prodMk measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))
  have hs : MeasurableSet {z : Ω × Plane | z.2.1.toNNReal ≤ t} :=
    measurableSet_le (measurable_real_toNNReal.comp measurable_snd.fst) measurable_const
  convert (NNReal.continuous_coe.measurable.comp hm).indicator hs using 1
  ext z
  by_cases h : z.2.1.toNNReal ≤ t <;> simp [h,p,indicator,value,slices]

theorem lp_known {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    [MeasurableSpace (Lp ℝ p (Clock.spaceTime n))] [BorelSpace (Lp ℝ p (Clock.spaceTime n))]
    [SecondCountableTopology (Lp ℝ p (Clock.spaceTime n))]
    {f : Ω → Lp ℝ p (Clock.spaceTime n)} (hp : p ≠ 0) (hp' : p ≠ ∞)
    {g : Ω × Plane → ℝ} (hg : Measurable g)
    (he : ∀ ω, (f ω : Plane → ℝ) =ᵐ[Clock.spaceTime n] fun z => g (ω,z)) :
    Measurable f := by
  apply dist_meas
  intro y
  have hm := hg.sub ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)
  have ht := ((hm.eNorm.pow_const p.toReal).lintegral_prod_right' (ν:=Clock.spaceTime n)).pow_const
    (1/p.toReal)
  convert ht using 1
  funext ω
  rw [Lp.edist_def,eLpNorm_congr_ae ((he ω).sub (EventuallyEq.rfl (f:=(y:Plane → ℝ))))]
  exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp'
    (hm.comp (f:=fun z => (ω,z)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem kept_meas {Z : Ω → Space} (hz : Measurable Z) (hf : ∀ s, seen Z s ≤ F s) (t : ℝ≥0) :
    Measurable[F t] (kept t ∘ Z) := by
  have hv := display_pred (show pastFilter hz ≤ F from hf)
  have hg := stopped_field hv t
  let : MeasurableSpace Ω := F t
  let (n : ℕ) : MeasurableSpace (Lp ℝ 1 (Clock.spaceTime n)) := borel _
  let (n : ℕ) : MeasurableSpace (Lp ℝ 2 (Clock.spaceTime n)) := borel _
  have (n : ℕ) : BorelSpace (Lp ℝ 1 (Clock.spaceTime n)) := ⟨rfl⟩
  have (n : ℕ) : BorelSpace (Lp ℝ 2 (Clock.spaceTime n)) := ⟨rfl⟩
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (Clock.spaceTime n) := by unfold Clock.spaceTime; infer_instance
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 1 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 2 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have hm (ω : Ω) (n : ℕ) :
      value (through t (Z ω)) =ᵐ[Clock.spaceTime n]
        {z : Plane | z.1.toNNReal ≤ t}.indicator (value (slices (display Z) ω)) := by
    rw [through_value]
    filter_upwards [display_eq Z ω n] with z hz
    by_cases hu : z ∈ {p : Plane | p.1.toNNReal ≤ t} <;> simp only [indicator,hu,hz,ite_true,ite_false]
  have hh : Measurable (fun ω => (kept t (Z ω)).val) := by
    refine Measurable.of_eval fun n => Measurable.prodMk ?_ ?_
    · exact lp_known (by norm_num) (by simp) hg fun ω =>
        (((through_valid t (Z ω)).one n).coeFn_toLp).trans (hm ω n)
    · exact lp_known (by norm_num) (by simp) hg fun ω =>
        (((through_valid t (Z ω)).two n).coeFn_toLp).trans (hm ω n)
  have he : Topology.IsInducing (fun e : Space => (e.val : ProductLp)) := ⟨rfl⟩
  apply measurable_of_isOpen
  intro U hU
  obtain ⟨s,hs,rfl⟩ := he.isOpen_iff.mp hU
  exact hh hs.measurableSet

end SHEClosed.Actual.Tight
