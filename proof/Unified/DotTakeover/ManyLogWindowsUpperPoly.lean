import Unified.DotTakeover.ManyLogWindowsUpper
import Unified.DotTakeover.SampleUpperPolyLiteralOriginal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.ManyLogProjectionPoly
open Unified.DotTakeover.ManyLogProjection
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

theorem white_same_pair_sample_upper {γ : ℝ}
    (d : Data 2 γ) (w : Windows) (p : ℕ→Pair.{u} 2 γ) {K : ℕ→ℝ}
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
  have hupper := Unified.DotTakeover.SampleUpperPoly.white_sample_upper_literal_original 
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
    (d : Data δ.val γ) (w : Windows) (p : ℕ→Pair.{u} δ.val γ) {K : ℕ→ℝ}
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
  have hupper := Unified.DotTakeover.SampleUpperPoly.marked_sample_upper_literal_original δ 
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
    (d : Data α γ) (w : Windows) (p : ℕ→Pair.{u} α γ) {K : ℕ→ℝ}
    (sample : Sampling d p K) (short : SelectedShortRate d.admissible p w.D.toNNReal d.b w.R)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} α γ Kp d.ρ Hp Gp) :
    Upper (w.values d p) := by
  by_cases h : α=2
  · subst α
    exact white_same_pair_sample_upper d w p sample short wp
  · let δ : Stable.Index := ⟨α,d.admissible.lower,lt_of_le_of_ne d.admissible.upper h⟩
    exact marked_same_pair_sample_upper δ d w p sample short wp

end Unified.DotTakeover.ManyLogProjectionPoly
#print axioms Unified.DotTakeover.ManyLogProjectionPoly.white_same_pair_sample_upper
#print axioms Unified.DotTakeover.ManyLogProjectionPoly.marked_same_pair_sample_upper
#print axioms Unified.DotTakeover.ManyLogProjectionPoly.same_pair_sample_upper
