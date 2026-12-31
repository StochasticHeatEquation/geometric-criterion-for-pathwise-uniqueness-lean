import Dot03Bridge.Pinned
import Dot03Bridge.Coefficient

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open Unified Unified.Gaussian Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus focus_meas)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge.ScaleScheme

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {T : ℝ≥0} {γ α β : ℝ} {B : ℝ → ℝ≥0∞}

/-- Use only the product-measure left-density clause of WeakData. -/
theorem weak_data (hT : 0 < T) (k x : ℝ) (h : Paths.WeakData P F α μ X u) :
    Paths.WeakData P (changed F hT) α (focus T k x μ) (process T k x X) (field T k x u) := by
  refine ⟨fun t => (focus_meas _ _ _).comp (h.adapted (T*t)),?_,
    h.cadlag.mono fun w hw => Jump.cadlag hT k x (X:=X) (w:=w) hw,
    fun e => (h.gaussian e).mono fun w hw => transformed_continuous T k x hw,
    field_predictable hT k x h.predictable,?_⟩
  · filter_upwards [h.initial] with w hw
    simp [process,hw]
  have a := ((MeasurePreserving.id P).quasiMeasurePreserving.prodMap (time_ac hT)).ae
    h.leftDensity
  filter_upwards [a,Measure.quasiMeasurePreserving_fst.ae h.cadlag,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
    with p hp hc ht
  change FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) ((T:ℝ)*p.2).toNNReal) =
    Paths.densityMeasure (u ((T:ℝ)*p.2).toNNReal p.1) at hp
  rw [time_coe T (show 0 < p.2 from ht).le] at hp
  rw [Jump.left hT k x (X:=X) (w:=p.1) hc (Real.toNNReal_pos.mpr ht)]
  exact focus_density hT k x
    ((SHEClosed.Joint.predictable_measurable F h.predictable).comp
      (show Measurable (fun y : ℝ => ((T*p.2.toNNReal,p.1),y)) by fun_prop)) hp

omit m in
theorem spatial (hT : 0 < T) (k γ x : ℝ) (b : Scheme α) (f : ℝ → ℝ) (u : Paths.Field Ω)
    (t : ℝ≥0) (w : Ω) (z : ℝ) :
    integrand 1 (amplitude (zoom hT k x b) γ (field T k x u)) (fun p => f p.2) t w z =
      ((T:ℝ)^(-k))^γ * integrand 1 (amplitude b γ u) (fun p => pullTest T x f p.2)
        (T*t) w (x+Real.sqrt T*z) := by
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  simp only [integrand,amp hT,pullTest,add_sub_cancel_left,inv_mul_cancel_left₀ hs.ne',
    Real.rpow_one]
  ring

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}

theorem white (hT : 0 < T) (x : ℝ) {b : Scheme 2} (sol : WhitePath W b γ μ X u) :
    let k := powerIndex 2 γ
    WhitePath (noise W hT x) (zoom hT k x b) γ (focus T k x μ) (process T k x X)
      (field T k x u) := by
  intro k
  have path := weak_data hT k x sol.data
  refine ⟨sol.range,path,?_⟩
  intro f hf
  let H := integrand 1 (amplitude b γ u) (fun p => pullTest T x f p.2)
  let G := integrand 1 (amplitude (zoom hT k x b) γ (field T k x u)) (fun p => f p.2)
  have hf' := isTest hT x hf
  have p : PredictableField F H := predictable_integrand (amplitude_pred b γ sol.data.predictable) 1
    (hf'.1.continuous.measurable.comp measurable_snd)
  have q : PredictableField (changed F hT) G := predictable_integrand
    (amplitude_pred (zoom hT k x b) γ path.predictable) 1 (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨_,l,a⟩ := sol.equation _ hf'
  have j : LocallySquareIntegrable P G := local_energy hT (spatial hT k γ x b f u) l
  have walsh (t : ℝ≥0) : ∀ᵐ w ∂P, localIntegral (noise W hT x) q j t w =
      (T:ℝ)^(-k-1/2) * localIntegral W p l (T*t) w := by
    have e := local_zoom W hT (spatial hT k γ x b f u) p l q j t
    rwa [coefficient hT sol.range.2 k rfl] at e
  have mf := hf.1.continuous
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,j,?_⟩
  filter_upwards [a,ae_all_iff.mpr fun n => walsh (denseSeq ℝ≥0 n)] with w hw he
  have eq : ∀ t, localIntegral (noise W hT x) q j t w =
        (T:ℝ)^(-k-1/2) * localIntegral W p l (T*t) w :=
    congrFun ((denseRange_denseSeq ℝ≥0).equalizer ((localIntegral_spec (noise W hT x) q j).1.1 w)
      (continuous_const.mul (((localIntegral_spec W p l).1.1 w).comp
        (continuous_const.mul continuous_id))) (funext he))
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    ms.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,eq t,process,pair_change hT k x _ mf,pair_change hT k x _ mf,e]
  ring

open Unified.Stable Unified.Local17.Zoom.Jump

omit m in
theorem marked_test (hT : 0 < T) (a : Index) (hg : γ < 1) (x : ℝ)
    (b : Scheme a.val) (u : Paths.Field Ω) (f : ℝ → ℝ) :
    let k := powerIndex a.val γ
    Jump.back a T x (fun z =>
      markField 1 (amplitude (zoom hT k x b) γ (field T k x u)) f z.1 z.2) =
      fun z => (T:ℝ)^(-k-1/2) * markField 1 (amplitude b γ u) (pullTest T x f) z.1 z.2 := by
  intro k
  funext ⟨w,t,y,r⟩
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm : max (r/markUnit a T) 0 = (T:ℝ)^(-(3/(2*a.val))) * max r 0 := by
    rw [mark_factor a hT,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  simp only [Jump.back,rescale,Prod.map_apply,markField,amp hT,mul_div_cancel₀ _ hT.ne',
    mul_div_cancel₀ _ hs.ne',add_sub_cancel,hm,pullTest,Real.rpow_one]
  have c : ((T:ℝ)^(-k))^γ * (T:ℝ)^(-(3/(2*a.val))) = (T:ℝ)^(-k-1/2) :=
    Jump.multiplier hT a hg
  rw [← c]
  simp only [div_eq_inv_mul]
  ring

theorem marked (hT : 0 < T) (x : ℝ) {b : Scheme δ.val} (sol : MarkedPath D b γ μ X u) :
    let k := powerIndex δ.val γ
    MarkedPath (scaledPRM D hT x) (zoom hT k x b) γ (focus T k x μ) (process T k x X)
      (field T k x u) := by
  intro k
  have p := weak_data hT k x sol.data
  refine ⟨sol.range,p,?_⟩
  intro f hf
  obtain ⟨_,I,hI,h⟩ := sol.equation _ (isTest hT x hf)
  have j := integral_change hT (marked_test hT δ sol.range.2 x b u f) hI
  have mf := hf.1.continuous
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,_,j,?_⟩
  filter_upwards [h] with w hw
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    ms.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,process,pair_change hT k x _ mf,pair_change hT k x _ mf,e]
  dsimp only [k]
  ring

theorem white_result (src : UnitInput.{v} 2 γ B) {b : Scheme 2} (s : WhitePath W b γ μ X u)
    (ht : 0 < T) (hb : β ∈ Ioo (0:ℝ) 1) : Result P F X μ 2 γ β B ht := by
  have ha : (1:ℝ) < 2 := by norm_num
  refine bridge_of_unit (k := powerIndex 2 γ) (B := B)
    s.data.adapted s.data.initial
    (heat_of_path (d := .white W) (b := b) (u := u) (γ := γ) (μ := μ) s)
    ?_ ha s.range.1 s.range.2 src.finite ht hb
  intro R hr x
  rw [process_eq,zoom_eq]
  exact src.unit (d := .white (noise W hr x)) (b := zoom hr (powerIndex 2 γ) x b)
    (u := field R (powerIndex 2 γ) x u) (white hr x s)

theorem marked_result (src : UnitInput.{v} δ.val γ B) {b : Scheme δ.val} (s : MarkedPath D b γ μ X u)
    (ht : 0 < T) (hb : β ∈ Ioo (0:ℝ) 1) : Result P F X μ δ.val γ β B ht := by
  refine bridge_of_unit (k := powerIndex δ.val γ) (B := B)
    s.data.adapted s.data.initial
    (heat_of_path (d := .marked D) (b := b) (u := u) (γ := γ) (μ := μ) s)
    ?_ δ.property.1 s.range.1 s.range.2
    src.finite ht hb
  intro R hr x
  rw [process_eq,zoom_eq]
  exact src.unit (d := .marked (scaledPRM D hr x)) (b := zoom hr (powerIndex δ.val γ) x b)
    (u := field R (powerIndex δ.val γ) x u) (marked hr x s)

/-- All original drivers and coefficient choices, with a bound independent
of the solution, centre, time horizon, shift and interval. -/
theorem descent (src : UnitInput.{v} α γ B) {d : Local16.ClockRoot.Driver P F α} {b : Scheme α}
    (s : Local16.SchemePath d b γ μ X u) (ht : 0 < T) (hb : β ∈ Ioo (0:ℝ) 1) :
    Result P F X μ α γ β B ht := by
  cases d with
  | white W => exact white_result src (W := W) (b := b) (u := u) s ht hb
  | marked D => exact marked_result src (D := D) (b := b) (u := u) s ht hb

end Dot03Bridge.ScaleScheme
#check Dot03Bridge.ScaleScheme.white_result
#check Dot03Bridge.ScaleScheme.marked_result
#print axioms Dot03Bridge.ScaleScheme.white
#print axioms Dot03Bridge.ScaleScheme.marked
#print axioms Dot03Bridge.ScaleScheme.white_result
#print axioms Dot03Bridge.ScaleScheme.marked_result

#check Dot03Bridge.ScaleScheme.descent
#print axioms Dot03Bridge.ScaleScheme.descent
