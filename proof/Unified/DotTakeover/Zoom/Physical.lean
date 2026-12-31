import Unified.Local17.ZoomRescaled
import Unified.Local16.StrongCoefficient
import Unified.Local16.RegBoundsActual

/- Scale the entire path from deterministic time zero.  Conditional estimates
   at R in the new filtration refer to exactly the original sigma field at TR.
   No fixed-time density hypothesis is used in constructing the new path. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Unified
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM focus focus_meas powerIndex)
open Unified.Local17.Zoom
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.Zoom
variable {T : ℝ≥0} {α γ : ℝ}

def scaled (hT : 0 < T) (k x : ℝ) (B : Fixed α) : Fixed α where
  ξ := B.ξ / (T:ℝ)^k
  pos := div_pos B.pos (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) _)
  A := (fun z => x + Real.sqrt T*z) ⁻¹' B.A
  interval := B.interval.preimage_mono (fun _ _ h =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)))
  bounded := fun h => by
    have c : Continuous (fun y : ℝ => (y-x)/Real.sqrt T) := by fun_prop
    apply ((B.bounded h).isCompact_closure.image c).isBounded.subset
    intro z hz
    refine ⟨x+Real.sqrt T*z,subset_closure hz,?_⟩
    simp only [add_sub_cancel_left,mul_div_cancel_left₀ _
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)).ne']
  full := fun h => by rw [B.full h, preimage_univ]

theorem parameters (B : Fixed α) (hT : 0 < T) (ht : (T:ℝ) ≤ 1)
    {x k R ξ : ℝ} (hx : |x| ≤ 1) (_hR : 0 < R)
    (hξ : B.ξ ≤ (T:ℝ)^k * ξ) (hA : Icc (-(1+R)) (1+R) ⊆ B.A) :
    (scaled hT k x B).ξ ≤ ξ ∧ Icc (-R) R ⊆ (scaled hT k x B).A := by
  refine ⟨(div_le_iff₀' (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) _)).mpr hξ,?_⟩
  intro z hz
  apply hA
  apply abs_le.mp
  have hr : Real.sqrt T ≤ 1 := (Real.sqrt_le_sqrt ht).trans_eq Real.sqrt_one
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact add_le_add hx ((mul_le_of_le_one_left (abs_nonneg z) hr).trans (abs_le.mpr hz))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM}

omit m in
theorem coefficient_change (hT : 0 < T) (k x γ : ℝ) (B : Fixed α)
    (u : Paths.Field Ω) (t : ℝ≥0) (w : Ω) (z : ℝ) :
    (amplitude (scaled hT k x B).scheme γ (field T k x u) t w z : ℝ) =
      ((T:ℝ)^(-k))^γ * (amplitude B.scheme γ u (T*t) w (x+Real.sqrt T*z) : ℝ) := by
  have hc := Real.rpow_nonneg (NNReal.coe_nonneg T) (-k)
  have hy : 0 ≤ (u (T*t) w (x+Real.sqrt T*z) : ℝ) := NNReal.coe_nonneg _
  have hm := Real.rpow_nonneg hc γ
  have hx : B.ξ / (T:ℝ)^k = (T:ℝ)^(-k) * B.ξ := by
    rw [Real.rpow_neg (NNReal.coe_nonneg _), div_eq_inv_mul]
  by_cases hz : x+Real.sqrt T*z ∈ B.A
  · simp only [Fixed.scheme,scaled,amplitude,mem_preimage,hz,ite_true,Real.coe_toNNReal',
      field_coe hT,hx,← mul_add,Real.mul_rpow hc (add_nonneg hy B.pos.le),
      Real.mul_rpow hc B.pos.le,← mul_sub]
    rw [mul_max_of_nonneg _ _ hm,mul_zero]
  · simp [Fixed.scheme,scaled,amplitude,hz]

/-- The left limit is transported on the original product measure. -/
theorem weak_change (hT : 0 < T) (k x : ℝ) (h : Paths.WeakData P F α μ X u) :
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

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

open Gaussian TopologicalSpace in
theorem white_scaled {W : WhiteNoise P F} (hT : 0 < T) (x : ℝ) (B : Fixed 2)
    (sol : WhitePath W B.scheme γ μ X u) :
    let k := powerIndex 2 γ
    WhitePath (noise W hT x) (scaled hT k x B).scheme γ (focus T k x μ)
      (process T k x X) (field T k x u) := by
  intro k
  have path := weak_change hT k x sol.data
  refine ⟨sol.range,path,?_⟩
  intro f hf
  let H := integrand 1 (amplitude B.scheme γ u) (fun p => pullTest T x f p.2)
  let G := integrand 1 (amplitude (scaled hT k x B).scheme γ (field T k x u)) (fun p => f p.2)
  have hf' := isTest hT x hf
  have p : PredictableField F H := predictable_integrand
    (amplitude_pred _ γ sol.data.predictable) 1 (hf'.1.continuous.measurable.comp measurable_snd)
  have q : PredictableField (changed F hT) G := predictable_integrand
    (amplitude_pred _ γ path.predictable) 1 (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨_,l,a⟩ := sol.equation _ hf'
  have e : ∀ t w z, G t w z = ((T:ℝ)^(-k))^γ * H (T*t) w (x+Real.sqrt T*z) := by
    intro t w z
    have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
    simp only [G,H,integrand,Real.rpow_one,coefficient_change hT,pullTest,
      add_sub_cancel_left,inv_mul_cancel_left₀ hs.ne']
    ring
  have j : LocallySquareIntegrable P G := local_energy hT e l
  have wid (t : ℝ≥0) : ∀ᵐ w ∂P, localIntegral (noise W hT x) q j t w =
      (T:ℝ)^(-k-1/2) * localIntegral W p l (T*t) w := by
    have a' := local_zoom W hT e p l q j t
    rwa [coefficient hT sol.range.2 k rfl] at a'
  have mf := hf.1.continuous
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,j,?_⟩
  filter_upwards [a,ae_all_iff.mpr fun n => wid (denseSeq ℝ≥0 n)] with w hw he
  have eq : ∀ t, localIntegral (noise W hT x) q j t w =
      (T:ℝ)^(-k-1/2) * localIntegral W p l (T*t) w :=
    congrFun ((denseRange_denseSeq ℝ≥0).equalizer ((localIntegral_spec (noise W hT x) q j).1.1 w)
      (continuous_const.mul (((localIntegral_spec W p l).1.1 w).comp
        (continuous_const.mul continuous_id))) (funext he))
  intro t
  obtain ⟨_,_,hi,eqn⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    ms.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,eq t,process,pair_change hT k x _ mf,pair_change hT k x _ mf,eqn]
  ring

open Stable Jump in
omit m in
theorem marked_change (hT : 0 < T) (a : Stable.Index) (hg : γ < 1) (x : ℝ)
    (B : Fixed a.val) (u : Paths.Field Ω) (f : ℝ → ℝ) :
    let k := powerIndex a.val γ
    back a T x (fun z => markField 1
      (amplitude (scaled hT k x B).scheme γ (field T k x u)) f z.1 z.2) =
      fun z => (T:ℝ)^(-k-1/2) * markField 1 (amplitude B.scheme γ u) (pullTest T x f) z.1 z.2 := by
  intro k
  funext ⟨w,t,y,r⟩
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm : max (r/markUnit a T) 0 = (T:ℝ)^(-(3/(2*a.val))) * max r 0 := by
    rw [mark_factor a hT,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  simp only [back,rescale,Prod.map_apply,markField,Real.rpow_one,coefficient_change hT,
    mul_div_cancel₀ _ hT.ne',mul_div_cancel₀ _ hs.ne',add_sub_cancel,hm]
  simp only [pullTest,div_eq_inv_mul (y-x) (Real.sqrt T)]
  have c : ((T:ℝ)^(-k))^γ * (T:ℝ)^(-(3/(2*a.val))) = (T:ℝ)^(-k-1/2) :=
    multiplier hT a hg
  rw [← c]
  ring

theorem marked_scaled {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hT : 0 < T) (x : ℝ) (B : Fixed a.val) (sol : MarkedPath D B.scheme γ μ X u) :
    let k := powerIndex a.val γ
    MarkedPath (Jump.scaledPRM D hT x) (scaled hT k x B).scheme γ (focus T k x μ)
      (process T k x X) (field T k x u) := by
  intro k
  have path := weak_change hT k x sol.data
  refine ⟨sol.range,path,?_⟩
  intro f hf
  obtain ⟨_,I,hI,h⟩ := sol.equation _ (isTest hT x hf)
  have j := Jump.integral_change hT (marked_change hT a sol.range.2 x B u f) hI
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

theorem scheme_scaled {d : ClockRoot.Driver P F α} (hT : 0 < T) (x : ℝ) (B : Fixed α)
    (sol : SchemePath d B.scheme γ μ X u) :
    let k := powerIndex α γ
    ∃ d' : ClockRoot.Driver P (changed F hT) α,
      SchemePath d' (scaled hT k x B).scheme γ (focus T k x μ)
        (process T k x X) (field T k x u) := by
  cases d with
  | white W => exact ⟨.white (noise W hT x),white_scaled (W:=W) hT x B sol⟩
  | marked D => exact ⟨.marked (Jump.scaledPRM D hT x),marked_scaled (D:=D) hT x B sol⟩

end Unified.DotTakeover.Zoom
