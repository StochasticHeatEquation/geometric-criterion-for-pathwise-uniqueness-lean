import Unified.DotTakeover.ManyLogWindowsBracket
import Unified.DotTakeover.JointSamplingReaders
import Unified.ManyLog.Gain

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.ManyLogProjection
open Unified.ManyLog (Data Windows Pair Sampling Upper)
open Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.JointSampling
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open Unified.DotTakeover.EarlyWindow (sampleTimes sampleCenters)
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid)
universe u v
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 2000000

theorem driver_white {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {α : ℝ}
    (L : ClockRoot.Driver P F α) (h : α=2) :
    ∃ W : WhiteNoise P F, (h ▸ L)=ClockRoot.Driver.white W := by
  cases L with
  | white W => exact ⟨W,rfl⟩
  | @marked δ D => exact (δ.property.2.ne h).elim

theorem driver_marked {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} {α : ℝ}
    (L : ClockRoot.Driver P F α) (δ : Stable.Index) (h : α=δ.val) :
    ∃ D : Stable.MarkedPRM δ P F, (h ▸ L)=ClockRoot.Driver.marked D := by
  cases L with
  | white W => exact (δ.property.2.ne h.symm).elim
  | @marked ε D =>
    have h' : ε=δ := Subtype.ext h
    subst δ
    exact ⟨D,rfl⟩

local instance : IsFiniteMeasure (volume.restrict sampleTimes) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleTimes,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
local instance : IsFiniteMeasure (volume.restrict sampleCenters) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,sampleCenters,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

theorem bracket_le_constant (f : ℝ×ℝ→ℝ) (hf : Measurable f) {C : ℝ}
    (hb : ∀ z, 0≤f z ∧ f z≤C) : bracket f≤C := by
  have ix (t : ℝ) : IntegrableOn (fun x=>f (t,x)) sampleCenters := by
    apply (integrable_const C).mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
    exact ae_of_all _ fun x=>by change ‖f (t,x)‖≤C; rw [Real.norm_of_nonneg (hb (t,x)).1]; exact (hb (t,x)).2
  have it : IntegrableOn (fun t=>∫ x in sampleCenters, f (t,x)) sampleTimes :=
    (bounded_read_integrable f hf hb).integral_prod_left
  have hxt (t : ℝ) : (∫ x in sampleCenters, f (t,x))≤4*C := by
    have hx := integral_mono (ix t) (integrable_const C) (fun x=>(hb (t,x)).2)
    rw [setIntegral_const,smul_eq_mul,centers_real] at hx
    exact hx
  unfold bracket
  have ht := integral_mono it (integrable_const (4*C)) hxt
  rw [setIntegral_const,smul_eq_mul,times_real] at ht
  linarith

theorem fixed_values_bound {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : ℕ→Pair.{u} α γ) (i n : ℕ) : w.values d p i n ≤ (w.η d i)⁻¹ := by
  have hb : ∀ j<w.J d i, w.sample d (p n) i j≤1 := by
    intro j hj
    have hs : w.sample d (p n) i j = bracket (oneMean d w (p n) i j) := by
      unfold Windows.sample _root_.Unified.ManyLog.Windows.bracket _root_.Unified.ManyLog.Windows.slab bracket
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact integral_congr_ae (same_observation_ae d w (p n) i j t x ht hj)
    rw [hs]
    exact bracket_le_constant _ (oneMean_data d w (p n) i j).1 (oneMean_data d w (p n) i j).2
  have hs : (∑ j ∈ Finset.range (w.J d i), w.sample d (p n) i j) ≤ (w.J d i:ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (w.J d i), (1:ℝ) := Finset.sum_le_sum fun j hj=>hb j (Finset.mem_range.mp hj)
      _ = _ := by simp
  unfold Windows.values _root_.Unified.ManyLog.average
  by_cases hJ : w.J d i=0
  · simp [hJ,(w.eta_positive d i).le]
  · have hJp : 0<(w.J d i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hJ
    have hη := w.eta_positive d i
    refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (mul_nonneg hJp.le hη.le))).trans_eq ?_
    field_simp

theorem upper_of_real_limsup {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : ℕ→Pair.{u} α γ)
    (h : Tendsto (fun i=>limsup (w.values d p i) atTop) atTop (𝓝 0)) :
    Upper (w.values d p) := by
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with i hi
  exact eventually_lt_of_limsup_lt hi (isBoundedUnder_of_eventually_le
    (Eventually.of_forall (fixed_values_bound d w p i)))

theorem white_same_pair_sample_upper {γ : ℝ}
    (d : Data 2 γ) (w : Windows) (p : ℕ→Pair.{0} 2 γ) {K : ℕ→ℝ}
    (sample : Sampling d p K) (short : SelectedShortRate d.admissible p w.D.toNNReal d.b w.R)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} 2 γ Kp d.ρ Hp Gp) :
    Upper (w.values d p) := by
  letI spaces : ∀ n, MeasurableSpace (p n).Ω := fun n => (p n).space
  letI probs : ∀ n, IsProbabilityMeasure (p n).P := fun n => (p n).prob
  letI comps : ∀ n, (p n).F.IsComplete (p n).P := fun n => (p n).complete
  letI rights : ∀ n, (p n).F.IsRightContinuous := fun n => (p n).rc
  choose D hD using fun n => driver_white (p n).input rfl
  have hX (n : ℕ) : SchemePath (ClockRoot.Driver.white (D n)) (p n).coef.scheme γ
      ((p n).base+(p n).inc) (p n).X (p n).x := by rw [← hD n]; exact (p n).upper
  have hY (n : ℕ) : SchemePath (ClockRoot.Driver.white (D n)) (p n).coef.scheme γ
      (p n).base (p n).Y (p n).y := by rw [← hD n]; exact (p n).lower
  have hleft (n : ℕ) : (p n).base.toMeasure≤((p n).base+(p n).inc).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl
  have ho (n : ℕ) := _root_.Unified.ManyLog.Ordinary.strong_order (p n).coef d.admissible (p n).upper (p n).lower
  have hex : HitLimit27.Exhausts (fun n => (p n).coef) := ⟨sample.offset,fun R _=>sample.exhausts R⟩
  obtain ⟨C,hC,e,he,he0,hed,hs1,hs2⟩ := selected_short_readers d.admissible p w.D.toNNReal short
  have hc0 : 0<w.c₀ := by unfold Windows.c₀; linarith [w.first_pos]
  have hupper := white_sample_upper_literal_original 
    (Ωn := fun n => (p n).Ω) (Wn := D)
    ⟨d.admissible.lower,d.admissible.upper⟩ ⟨d.admissible.power,d.admissible.sub⟩
    hex hX hY hleft ho (fun n=>(p n).m_pos) (fun n=>(p n).initial_mass)
    sample.mass sample.diverges d.G_pos sample.low w.D.toNNReal (D_large4 w)
    d.b d.σ d.ρ w.H w.c₀ w.C₀ w.C₁ w.R C
    d.b_pos d.sigma_pos d.sigma_lt d.rho_lt d.room₁ d.room₂
    w.H_large w.C₁_pos w.R_large (zero_le_one.trans hC) hc0 w.C₀_pos d.sigma_k wp
    (by
      refine Eventually.of_forall fun i=>⟨e,he,hed,?_⟩
      filter_upwards [hs1 i] with n hn
      simpa only [← hD n] using hn)
    (by
      refine Eventually.of_forall fun i=>⟨e,he,hed,?_⟩
      filter_upwards [hs2 i] with n hn
      intro t ht ht' x hx gp j
      simpa only [← hD n] using hn t x hx j)
  apply upper_of_real_limsup d w p
  convert hupper using 1
  funext i
  congr 1
  funext n
  exact same_normalized_values d w p i n

theorem marked_same_pair_sample_upper (δ : Stable.Index) {γ : ℝ}
    (d : Data δ.val γ) (w : Windows) (p : ℕ→Pair.{0} δ.val γ) {K : ℕ→ℝ}
    (sample : Sampling d p K) (short : SelectedShortRate d.admissible p w.D.toNNReal d.b w.R)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} δ.val γ Kp d.ρ Hp Gp) :
    Upper (w.values d p) := by
  letI spaces : ∀ n, MeasurableSpace (p n).Ω := fun n => (p n).space
  letI probs : ∀ n, IsProbabilityMeasure (p n).P := fun n => (p n).prob
  letI comps : ∀ n, (p n).F.IsComplete (p n).P := fun n => (p n).complete
  letI rights : ∀ n, (p n).F.IsRightContinuous := fun n => (p n).rc
  choose D hD using fun n => driver_marked (p n).input δ rfl
  have hX (n : ℕ) : SchemePath (ClockRoot.Driver.marked (D n)) (p n).coef.scheme γ
      ((p n).base+(p n).inc) (p n).X (p n).x := by rw [← hD n]; exact (p n).upper
  have hY (n : ℕ) : SchemePath (ClockRoot.Driver.marked (D n)) (p n).coef.scheme γ
      (p n).base (p n).Y (p n).y := by rw [← hD n]; exact (p n).lower
  have hleft (n : ℕ) : (p n).base.toMeasure≤((p n).base+(p n).inc).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl
  have ho (n : ℕ) := _root_.Unified.ManyLog.Ordinary.strong_order (p n).coef d.admissible (p n).upper (p n).lower
  have hex : HitLimit27.Exhausts (fun n => (p n).coef) := ⟨sample.offset,fun R _=>sample.exhausts R⟩
  obtain ⟨C,hC,e,he,he0,hed,hs1,hs2⟩ := selected_short_readers d.admissible p w.D.toNNReal short
  have hc0 : 0<w.c₀ := by unfold Windows.c₀; linarith [w.first_pos]
  have hupper := marked_sample_upper_literal_original δ 
    (Ωn := fun n => (p n).Ω) (Dn := D)
    ⟨d.admissible.lower,d.admissible.upper⟩ ⟨d.admissible.power,d.admissible.sub⟩
    hex hX hY hleft ho (fun n=>(p n).m_pos) (fun n=>(p n).initial_mass)
    sample.mass sample.diverges d.G_pos sample.low w.D.toNNReal (D_large4 w)
    d.b d.σ d.ρ w.H w.c₀ w.C₀ w.C₁ w.R C
    d.b_pos d.sigma_pos d.sigma_lt d.rho_lt d.room₁ d.room₂
    w.H_large w.C₁_pos w.R_large (zero_le_one.trans hC) hc0 w.C₀_pos d.sigma_k wp
    (by
      refine Eventually.of_forall fun i=>⟨e,he,hed,?_⟩
      filter_upwards [hs1 i] with n hn
      simpa only [← hD n] using hn)
    (by
      refine Eventually.of_forall fun i=>⟨e,he,hed,?_⟩
      filter_upwards [hs2 i] with n hn
      intro t ht ht' x hx gp j
      simpa only [← hD n] using hn t x hx j)
  apply upper_of_real_limsup d w p
  convert hupper using 1
  funext i
  congr 1
  funext n
  exact same_normalized_values d w p i n

/-- Same actual selected physical sequence, both homogeneous original
drivers. The original Type0 sample-upper theorem is called directly;
the original short-rate hypotheses have been derived, not assumed. -/
theorem same_pair_sample_upper {α γ : ℝ}
    (d : Data α γ) (w : Windows) (p : ℕ→Pair.{0} α γ) {K : ℕ→ℝ}
    (sample : Sampling d p K) (short : SelectedShortRate d.admissible p w.D.toNNReal d.b w.R)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} α γ Kp d.ρ Hp Gp) :
    Upper (w.values d p) := by
  by_cases h : α=2
  · subst α
    exact white_same_pair_sample_upper d w p sample short wp
  · let δ : Stable.Index := ⟨α,d.admissible.lower,lt_of_le_of_ne d.admissible.upper h⟩
    exact marked_same_pair_sample_upper δ d w p sample short wp

end Unified.DotTakeover.ManyLogProjection
#print axioms Unified.DotTakeover.ManyLogProjection.driver_white
#print axioms Unified.DotTakeover.ManyLogProjection.driver_marked
#print axioms Unified.DotTakeover.ManyLogProjection.fixed_values_bound
#print axioms Unified.DotTakeover.ManyLogProjection.upper_of_real_limsup
#print axioms Unified.DotTakeover.ManyLogProjection.white_same_pair_sample_upper
#print axioms Unified.DotTakeover.ManyLogProjection.marked_same_pair_sample_upper
#print axioms Unified.DotTakeover.ManyLogProjection.same_pair_sample_upper

