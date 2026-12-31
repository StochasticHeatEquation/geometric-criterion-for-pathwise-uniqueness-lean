import DS5Recenter

/-! Recenter both stochastic equations at unit time scale. In particular
    the stable integrator is the image of the original Poisson measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Local16 Unified.Local16.Strong SheTheorem
open Unified.Theory07.Killing
open DS5.Success
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEUnified.PairFive.Restart (Seed CenterRoom)
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Ordered
set_option maxHeartbeats 1600000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
universe u v
variable {Ω : Type*} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
  {x y : State} {E : Type} [MeasurableSpace E] {f : Reader E} {N : Ω → E}
  {ρ : Measure E} {L : Laws E} [IsMarkovKernel L]
  {α γ k c C H R m ξ₀ r₀ : ℝ} {J : ℕ} {j : Stable.Index}

open Unified.Local17 Unified.Local17.Zoom
open Unified.Local17.Physical (focus focus_meas)
open SHEClosed.Actual (amplitude amplitude_pred)
variable {μ : State} {X Y : Paths.Process Ω} {u : Paths.Field Ω}


open Gaussian

theorem move_white {reg : Fixed 2} {W : WhiteNoise P F}
    (a : ℝ) (h : WhitePath W reg.scheme γ μ X u) :
    WhitePath (noise W (show (0:ℝ≥0) < 1 from one_pos) a) (move reg a).scheme γ
      (focus ((1:ℝ≥0):ℝ) 0 a μ) (Zoom.process 1 0 a X) (field 1 0 a u) := by
  have ht : (0:ℝ≥0) < 1 := one_pos
  have data := recenter a h.data
  refine ⟨h.range,data,?_⟩
  intro f hf
  let A := SHEClosed.Actual.amplitude reg.scheme γ u
  have hp := amplitude_pred reg.scheme γ h.data.predictable
  suffices aux : ∀ (v : Paths.Field Ω) (pv : Paths.PredictableField (changed F ht).predictable v),
      v = field 1 0 a A → Gaussian.WeakIdentity (noise W ht a) 1 (focus ((1:ℝ≥0):ℝ) 0 a μ)
        (Zoom.process 1 0 a X) v pv f hf from aux _ _ (amp_one reg a γ u)
  intro v pv eq
  subst v
  let G := Gaussian.integrand 1 (field 1 0 a A) (fun p => f p.2)
  let B := Gaussian.integrand 1 A (fun p => pullTest 1 a f p.2)
  have hf' := isTest ht a hf
  have p : PredictableField F B := Gaussian.predictable_integrand hp 1
    (hf'.1.continuous.measurable.comp measurable_snd)
  have q : PredictableField (changed F ht) G := Gaussian.predictable_integrand pv 1
    (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨_,l,h0⟩ := h.equation _ hf'
  have j : LocallySquareIntegrable P G :=
    local_energy ht (spatial_integrand ht 0 1 a f A) l
  have walsh (t : ℝ≥0) : ∀ᵐ w ∂P, localIntegral (noise W ht a) q j t w =
      localIntegral W p l (1*t) w := by
    simpa [Zoom.factor] using local_zoom W ht (spatial_integrand ht 0 1 a f A) p l q j t
  have mf := hf.1.continuous
  have second := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,j,?_⟩
  filter_upwards [h0,ae_all_iff.mpr fun n => walsh (denseSeq ℝ≥0 n)] with w hw he
  have eq : ∀ t, localIntegral (noise W ht a) q j t w = localIntegral W p l (1*t) w :=
    congrFun ((denseRange_denseSeq ℝ≥0).equalizer
      ((localIntegral_spec (noise W ht a) q j).1.1 w)
      (((localIntegral_spec W p l).1.1 w).comp (continuous_const.mul continuous_id))
      (funext he))
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (1*t)
  obtain ⟨ii,ei⟩ := drift_change ht 0 a (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    second.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,eq t,Zoom.process,pair_change ht 0 a _ mf,pair_change ht 0 a _ mf,e]
  simp [A,B]

open Zoom.Jump

theorem move_jumps (a : ℝ) (j : Stable.Index) (A : Paths.Field Ω) (f : ℝ → ℝ) :
    back j 1 a (fun z => markField 1 (field 1 0 a A) f z.1 z.2) =
      fun z => (1:ℝ) * markField 1 A (pullTest 1 a f) z.1 z.2 := by
  funext ⟨w,t,y,r⟩
  simp [Jump.back,Jump.rescale,Jump.markUnit,markField,field,pullTest]

theorem move_marked {reg : Fixed j.val} {D : MarkedPRM j P F}
    (a : ℝ) (h : MarkedPath D reg.scheme γ μ X u) :
    MarkedPath (scaledPRM D (show (0:ℝ≥0) < 1 from one_pos) a) (move reg a).scheme γ
      (focus ((1:ℝ≥0):ℝ) 0 a μ) (Zoom.process 1 0 a X) (field 1 0 a u) := by
  have ht : (0:ℝ≥0) < 1 := one_pos
  refine ⟨h.range,recenter a h.data,?_⟩
  intro f hf
  rw [amp_one]
  obtain ⟨_,I,hI,h0⟩ := h.equation _ (isTest ht a hf)
  have p := integral_change ht (move_jumps a j _ f) hI
  have mf := hf.1.continuous
  have second := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,_,p,?_⟩
  filter_upwards [h0] with w hw t
  obtain ⟨_,_,hi,e⟩ := hw (1*t)
  obtain ⟨ii,ei⟩ := drift_change ht 0 a (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    second.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,Zoom.process,pair_change ht 0 a _ mf,pair_change ht 0 a _ mf,e]
  simp

#print axioms move_white
#print axioms move_jumps
#print axioms move_marked
end DS5.Ordered
