import L13PastRows
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/- The deterministic time differentiation is done with spatial input (s,y)
   as a parameter. The second differentiation uses the predictable Past.field.
   No jointly measurable choice of representatives of a random Lp class is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Metric
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB.Bridge
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 Unified.LinearInputs16.Unique
open Unified.Physical27 SHEUnified.R2
open OrderChain.Smooth (Frame)
open OrderChain.Terminal (sq from_second)
open OrderChain.Projection
open AnyRank.Caps (asRow asRow_eq)
open scoped AnyRank.Stability
set_option maxHeartbeats 1500000

namespace Row25
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {f : ℝ → ℝ} {D : Domain} {M L : ℝ} {b v : ScalarField Ω}

/- Differentiation with parameters in an arbitrary sigma-finite space. -/
def avg (n : ℕ) (r : ℝ) (g : ℝ → ℝ) :=
  ⨍ t in closedBall r (Past.radius n), g t

lemma avg_bound {g : ℝ → ℝ} (hg : ∀ t, ‖g t‖ ≤ M) (n : ℕ) (r : ℝ) :
    ‖avg n r g‖ ≤ M := by
  let S := closedBall r (Past.radius n)
  have hp : 0 < volume.real S := by
    dsimp only [S]
    rw [Real.volume_real_closedBall (Past.radius_pos n).le]
    exact mul_pos (by norm_num) (Past.radius_pos n)
  have h : ‖∫ t in S, g t‖ ≤ M * volume.real S :=
    norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top (fun t _ => hg t)
  rw [avg,setAverage_eq,smul_eq_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (inv_mul_le_iff₀ hp).mpr (h.trans_eq (mul_comm _ _))

lemma avg_meas {g : Ω → ℝ → ℝ} (hm : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable (fun p : Ω × ℝ => avg n p.2 (g p.1)) := by
  let H := fun p : (Ω × ℝ) × ℝ =>
    (closedBall p.1.2 (Past.radius n)).indicator (g p.1.1) p.2
  have hH : Measurable H := by
    have he : MeasurableSet {p : (Ω × ℝ) × ℝ | p.2 ∈ closedBall p.1.2 (Past.radius n)} :=
      measurableSet_le (measurable_snd.dist measurable_fst.snd) measurable_const
    exact (hm.comp (measurable_fst.fst.prodMk measurable_snd)).indicator he
  have e (p : Ω × ℝ) : avg n p.2 (g p.1) =
      (2 * Past.radius n)⁻¹ * ∫ t, H (p,t) := by
    rw [avg,setAverage_eq,Real.volume_real_closedBall (Past.radius_pos n).le,smul_eq_mul]
    dsimp only [H]
    rw [integral_indicator measurableSet_closedBall]
  simp_rw [e]
  exact measurable_const.mul (hH.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

lemma diff_param [SFinite P] {g : Ω → ℝ → ℝ}
    (hm : Measurable (Function.uncurry g)) (hi : ∀ᵐ ω ∂P, Integrable (g ω)) :
    ∀ᵐ r ∂(volume : Measure ℝ), ∀ᵐ ω ∂P,
      Tendsto (fun n => avg n r (g ω)) atTop (𝓝 (g ω r)) := by
  have he : MeasurableSet {p : Ω × ℝ |
      Tendsto (fun n => avg n p.2 (g p.1)) atTop (𝓝 (g p.1 p.2))} := by
    have hh := measurableSet_tendsto (l:=atTop) (𝓝 (0:ℝ)) (f:=fun n (p : Ω × ℝ) =>
      dist (avg n p.2 (g p.1)) (Function.uncurry g p)) (fun n => (avg_meas hm n).dist hm)
    have he : {p : Ω × ℝ | Tendsto (fun n => avg n p.2 (g p.1)) atTop (𝓝 (g p.1 p.2))} =
        {p : Ω × ℝ | Tendsto (fun n => dist (avg n p.2 (g p.1)) (Function.uncurry g p))
          atTop (𝓝 (0:ℝ))} := Set.ext fun _ => tendsto_iff_dist_tendsto_zero
    rw [he]
    exact hh
  apply (Measure.ae_ae_comm (p:=fun ω r =>
    Tendsto (fun n => avg n r (g ω)) atTop (𝓝 (g ω r))) he).mp
  filter_upwards [hi] with ω hω
  have h := IsUnifLocDoublingMeasure.ae_tendsto_average volume hω.locallyIntegrable 1
  have hr : Tendsto Past.radius atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall Past.radius_pos⟩
  filter_upwards [h] with r h
  exact h (fun _ => r) Past.radius hr
    (Eventually.of_forall fun n => mem_closedBall_self (by simpa using (Past.radius_pos n).le))

/- The time interval is part of the test, so that the plane integral only
   uses a representative where the identity from Past.field_eq holds. -/
def stripF (T : ℝ≥0) (f : ℝ → ℝ) (p : Plane) :=
  (Ioc (0:ℝ) (T:ℝ)).indicator (fun _ => (1:ℝ)) p.1 * f p.2

def traceF (T : ℝ≥0) (f : ℝ → ℝ) (g : Plane → ℝ) (t : ℝ) :=
  ∫ y, g (t,y) * stripF T f (t,y)

lemma strip_meas (T : ℝ≥0) (hf : Measurable f) : Measurable (stripF T f) :=
  ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst).mul
    (hf.comp measurable_snd)

lemma strip_mem (T : ℝ≥0) (hf : Measurable f) (h₂ : MemLp f 2 volume) :
    MemLp (stripF T f) 2 volume := by
  apply (memLp_two_iff_integrable_sq (strip_meas T hf).aestronglyMeasurable).mpr
  have ht := memLp_indicator_const (μ:=(volume : Measure ℝ))
    (s:=Ioc (0:ℝ) (T:ℝ)) 2 measurableSet_Ioc.nullMeasurableSet (1:ℝ)
    (Or.inr measure_Ioc_lt_top.ne)
  rw [Measure.volume_eq_prod ℝ ℝ]
  simpa only [stripF,mul_pow] using ht.integrable_sq.mul_prod h₂.integrable_sq

def panel (T : ℝ≥0) (f : ℝ → ℝ) (n : ℕ) (r : ℝ) (p : Plane) :=
  (volume.real (closedBall r (Past.radius n)))⁻¹ *
    (Prod.fst ⁻¹' closedBall r (Past.radius n)).indicator (stripF T f) p

lemma panel_mem (T : ℝ≥0) (hf : Measurable f) (h₂ : MemLp f 2 volume) (n : ℕ) (r : ℝ) :
    MemLp (panel T f n r) 2 volume :=
  ((strip_mem T hf h₂).indicator (measurable_fst measurableSet_closedBall).nullMeasurableSet).const_mul _

def tube (T : ℝ≥0) (hf : Measurable f) (h₂ : MemLp f 2 volume) (n : ℕ) (r : ℝ) : Space :=
  (panel_mem T hf h₂ n r).toLp _

lemma strip_ae {g : Plane → ℝ} {Y : Space}
    (hg : g =ᵐ[Clock.spaceTime T] (Y : Plane → ℝ)) :
    ∀ᵐ p ∂volume, g p * stripF T f p = Y p * stripF T f p := by
  rw [spaceTime_eq] at hg
  filter_upwards [(ae_restrict_iff' (measurable_fst measurableSet_Ioc)).mp hg] with p hp
  by_cases h : p.1 ∈ Ioc (0:ℝ) (T:ℝ)
  · rw [hp h]
  · simp only [stripF,indicator_of_notMem h,zero_mul,mul_zero]

lemma trace_integrable (hf : Measurable f) (h₂ : MemLp f 2 volume)
    {g : Plane → ℝ} {Y : Space} (hg : g =ᵐ[Clock.spaceTime T] (Y : Plane → ℝ)) :
    Integrable (traceF T f g) := by
  have hi : Integrable (fun p : Plane => g p * stripF T f p) volume := by
    refine (L2.integrable_inner (𝕜:=ℝ) ((strip_mem T hf h₂).toLp _) Y).congr ?_
    filter_upwards [(strip_mem T hf h₂).coeFn_toLp,strip_ae (f:=f) hg] with p he hp
    rw [Real.inner_apply,he,hp,mul_comm]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi
  exact hi.integral_prod_left

lemma tube_read (hf : Measurable f) (h₂ : MemLp f 2 volume) (n : ℕ) (r : ℝ)
    {g : Plane → ℝ} {Y : Space} (hg : g =ᵐ[Clock.spaceTime T] (Y : Plane → ℝ)) :
    ⟪tube T hf h₂ n r,Y⟫ = avg n r (traceF T f g) := by
  let S := closedBall r (Past.radius n)
  let H := fun p : Plane => (volume.real S)⁻¹ *
    (Prod.fst ⁻¹' S).indicator (fun q => g q * stripF T f q) p
  have he : (fun p => ⟪tube T hf h₂ n r p,Y p⟫) =ᵐ[volume] H := by
    filter_upwards [(panel_mem T hf h₂ n r).coeFn_toLp,strip_ae (f:=f) hg] with p hx hp
    change tube T hf h₂ n r p = _ at hx
    rw [Real.inner_apply,hx]
    by_cases hh : p ∈ Prod.fst ⁻¹' S
    · dsimp only [panel,H]
      rw [indicator_of_mem hh,indicator_of_mem hh,hp]
      ring
    · dsimp only [H,panel]
      rw [indicator_of_notMem hh,indicator_of_notMem hh,mul_zero,zero_mul]
  have hi : Integrable H volume :=
    (L2.integrable_inner (𝕜:=ℝ) (tube T hf h₂ n r) Y).congr he
  rw [L2.inner_def,integral_congr_ae he]
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [integral_prod _ hi,avg,setAverage_eq,smul_eq_mul,← integral_indicator measurableSet_closedBall,
    ← integral_const_mul]
  change (∫ t : ℝ, ∫ y : ℝ, H (t,y)) =
    ∫ t : ℝ, (volume.real S)⁻¹ * S.indicator (traceF T f g) t
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ S
  · have ht' (y : ℝ) : (t,y) ∈ Prod.fst ⁻¹' S := ht
    rw [indicator_of_mem ht,traceF,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only [H]; rw [indicator_of_mem (ht' y)])
  · have ht' (y : ℝ) : (t,y) ∉ Prod.fst ⁻¹' S := ht
    have hh (y : ℝ) : H (t,y) = 0 := by dsimp only [H]; rw [indicator_of_notMem (ht' y),mul_zero]
    simp only [hh,indicator_of_notMem ht,integral_zero,mul_zero]

lemma trace_meas {g : Ω → Plane → ℝ} (hf : Measurable f)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : Ω × ℝ => traceF T f (g p.1) p.2) := by
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ =>
      g p.1.1 (p.1.2,p.2) * stripF T f (p.1.2,p.2)) :=
    (hg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
      ((strip_meas T hf).comp (measurable_fst.snd.prodMk measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

/- Deterministic kernel averages. The input time s is independent of
   the averaging variable. The time diagonal is removed only under
   the diffuse input clock, never at an atom of the starting law. -/
def beam (D : Domain) (T : ℝ≥0) (q : Plane) : Plane → ℝ :=
  emit D T (q.1.toNNReal,q.2)

lemma beam_eq (hD : ValidDomain D) (T : ℝ≥0) (q : Plane) :
    beam D T q =ᵐ[Clock.spaceTime T] ⇑((stableHeat D).atom T q.1.toNNReal q.2) :=
  (stable_atom_analytic D hD T q.1.toNNReal q.2).symm.filter_mono
    (ae_mono (Unified.LinearInputs16.time_le T))

lemma beam_meas (D : Domain) (T : ℝ≥0) : Measurable (Function.uncurry (beam D T)) := by
  have hs : Measurable (fun p : Plane × Plane => (p.1.1.toNNReal:ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst.fst.real_toNNReal
  exact Measurable.ite ((measurableSet_lt hs measurable_snd.fst).inter
    (measurableSet_lt measurable_snd.fst measurable_const))
    ((analyticKernel_joint D).comp (((measurable_snd.fst.sub hs).prodMk
      measurable_fst.snd).prodMk measurable_snd.snd)) measurable_const

lemma beam_trace (hD : ValidDomain D) (T : ℝ≥0) (f : ℝ → ℝ) (q : Plane) (r : ℝ) :
    traceF T f (beam D T q) r =
      if (q.1.toNNReal:ℝ) < r ∧ r < (T:ℝ) then
        propTest (spatialDomain D) (analyticRows D hD) f r.toNNReal q.1.toNNReal q.2
      else 0 := by
  split
  · rename_i hr
    have hpos := lt_of_le_of_lt q.1.toNNReal.property hr.1
    have hmem : r ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hpos,hr.2.le⟩
    have hlt : q.1.toNNReal < r.toNNReal := by
      apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ hpos.le]
      exact hr.1
    rw [prop_before hD hlt]
    simp only [traceF,stripF,beam,emit,if_pos hr,indicator_of_mem hmem,one_mul,
      OrderChain.Spread.obs,Real.coe_toNNReal r hpos.le]
  · rename_i hr
    simp only [traceF,beam,emit,if_neg hr,zero_mul,integral_zero]

lemma tube_bound (hD : ValidDomain D) (hf : Measurable f) (h₂ : MemLp f 2 volume)
    (hm : ∀ z, ‖f z‖ ≤ M) (T : ℝ≥0) (n : ℕ) (r : ℝ) (q : Plane) :
    ‖⟪tube T hf h₂ n r,(stableHeat D).atom T q.1.toNNReal q.2⟫‖ ≤ M := by
  rw [tube_read hf h₂ n r (beam_eq hD T q)]
  apply avg_bound
  intro t
  rw [beam_trace hD]
  split
  · exact test_bound (analyticRows_dom D hD) (spatialDomain_meas D) hm _ _ _
  · rw [norm_zero]
    exact (norm_nonneg _).trans (hm 0)

lemma input_time (T : ℝ≥0) (r : ℝ) :
    ∀ᵐ q ∂Clock.spaceTime T, 0 < q.1 ∧ q.1 ≠ r := by
  rw [Clock.spaceTime]
  have ht : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 < s ∧ s ≠ r := by
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ r := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hne]
      with s hs hn using ⟨hs.1,hn⟩
  exact Measure.quasiMeasurePreserving_fst.ae ht

theorem kernel_average (hD : ValidDomain D) (T : ℝ≥0)
    (hf : Measurable f) (h₂ : MemLp f 2 volume) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ q ∂Clock.spaceTime T,
      Tendsto (fun n => ⟪tube T hf h₂ n r,(stableHeat D).atom T q.1.toNNReal q.2⟫)
        atTop (𝓝 (propTest (spatialDomain D) (analyticRows D hD) f r.toNNReal
          q.1.toNNReal q.2)) := by
  have diff := diff_param (P:=(volume : Measure Plane))
    (g:=fun q => traceF T f (beam D T q))
    (trace_meas hf (beam_meas D T))
    (ae_of_all _ fun q => trace_integrable hf h₂ (beam_eq hD T q))
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_of_ae diff,ae_restrict_mem measurableSet_Ioo] with r h hr
  filter_upwards [h.filter_mono (ae_mono (Unified.LinearInputs16.time_le T)),input_time T r] with q hq hs
  have e : traceF T f (beam D T q) r =
      propTest (spatialDomain D) (analyticRows D hD) f r.toNNReal q.1.toNNReal q.2 := by
    rw [beam_trace hD,Real.coe_toNNReal q.1 hs.1.le]
    rcases hs.2.lt_or_gt with hlt|hlt
    · rw [if_pos ⟨hlt,hr.2⟩]
    · have hgt : r.toNNReal < q.1.toNNReal := by
        apply NNReal.coe_lt_coe.mp
        rwa [Real.coe_toNNReal _ hr.1.le,Real.coe_toNNReal _ hs.1.le]
      have hn : ¬ (q.1 < r ∧ r < (T:ℝ)) := fun h => hlt.not_gt h.1
      rw [if_neg hn,propTest,if_neg hgt.ne',if_neg hgt.not_gt]
  rw [← e]
  exact hq.congr' (Eventually.of_forall fun n => (tube_read hf h₂ n r (beam_eq hD T q)).symm)

/- A scalar continuity statement at the terminal time. Both sides use
   exactly the same integral. The deterministic observation time remains
   inside the stop on the right. -/
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

lemma second_meas {u : ScalarField Ω} (h : Group16Stop.FieldL2 P F T u) :
    Measurable (fun p : Ω × Plane => ‖slice u p.1 p.2‖ₑ ^ 2) :=
  (show Tail.Pred F u from h.pred).meas.eNorm.pow_const (2:ℕ)

lemma second_prod {u : ScalarField Ω} (h : Group16Stop.FieldL2 P F T u) :
    sq P T u = ∫⁻ p : Ω × Plane, ‖slice u p.1 p.2‖ₑ ^ 2 ∂P.prod (Clock.spaceTime T) :=
  OrderChain.Borel.sq_prod T h.pred

theorem input_second {V : ℕ → ScalarField Ω} {u : ScalarField Ω} {C : ℝ}
    (hv : Group16Stop.FieldL2 P F T v) (hfin : sq P T v ≠ ∞)
    (hV : ∀ n, Group16Stop.FieldL2 P F T (V n)) (hu : Group16Stop.FieldL2 P F T u)
    (hdom : ∀ n ω p, ‖slice (V n-u) ω p‖ ≤ C * ‖slice v ω p‖)
    (hlim : ∀ᵐ p ∂Clock.spaceTime T, ∀ ω,
      Tendsto (fun n => slice (V n) ω p) atTop (𝓝 (slice u ω p))) :
    Tendsto (fun n => sq P T (V n-u)) atTop (𝓝 0) := by
  let R := P.prod (Clock.spaceTime T)
  let H := fun p : Ω × Plane => (ENNReal.ofReal C)^2 * ‖slice v p.1 p.2‖ₑ ^ 2
  let U := fun n (p : Ω × Plane) => ‖slice (V n-u) p.1 p.2‖ₑ ^ 2
  have hi : (∫⁻ p, H p ∂R) ≠ ∞ := by
    rw [second_prod hv] at hfin
    dsimp only [H,R]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin
  have hb (n) : ∀ᵐ p ∂R, U n p ≤ H p := by
    filter_upwards with p
    dsimp only [U,H]
    rw [← mul_pow]
    refine pow_le_pow_left₀ zero_le ?_ 2
    rw [← ofReal_norm,← ofReal_norm,mul_comm (ENNReal.ofReal C),
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hdom n _ _).trans_eq (mul_comm _ _))
  have hl : ∀ᵐ p ∂R, Tendsto (fun n => U n p) atTop (𝓝 0) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=P) (ν:=Clock.spaceTime T)).ae hlim]
      with p hp
    have h := ENNReal.Tendsto.pow (n:=2)
      (((hp p.1).sub (tendsto_const_nhds (x:=slice u p.1 p.2))).eNorm)
    rw [sub_self,eNorm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact h
  have h := tendsto_lintegral_of_dominated_convergence (μ:=R) (F:=U) (f:=fun _ => 0)
    H (fun n => second_meas ((hV n).sub hu)) hb hi hl
  rw [lintegral_zero] at h
  exact h.congr' (Eventually.of_forall fun n => (second_prod ((hV n).sub hu)).symm)

theorem scalar_same {V : ℕ → ScalarField Ω} {u : ScalarField Ω}
    (B : Integral P F T) (ha : ScalarAdapted B) (hvar : B.a = 2)
    (hV : ∀ n, Group16Stop.FieldL2 P F T (V n)) (hu : Group16Stop.FieldL2 P F T u)
    (hl : Tendsto (fun n => sq P T (V n-u)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n => B.scalar (V n) T) atTop (B.scalar u T) := by
  let X := fun n => B.scalar (V n-u) T
  have hm (n) : Measurable (X n) := (ha _ ((hV n).sub hu) T le_rfl).mono (F.le T) le_rfl
  have ht := ENNReal.Tendsto.const_mul (a:=2) hl (Or.inr (by norm_num))
  rw [mul_zero] at ht
  have hx : Tendsto (fun n => eLpNorm (X n) 2 P) atTop (𝓝 0) := by
    apply from_second hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) ?_
    intro n
    by_cases hf : sq P T (V n-u) = ∞
    · simp [hf]
    have hg := B.scalar_variance _ ((hV n).sub hu) hf
    rw [hvar] at hg
    simpa [X,OrderChain.Terminal.sq] using hg
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=2) two_ne_zero
  exact hx.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae (scalar_sub B (hV n) hu))

def approx (D : Domain) (T : ℝ≥0) (b v : ScalarField Ω)
    (hf : Measurable f) (h₂ : MemLp f 2 volume) (r : ℝ) (n : ℕ) :=
  coord (tube T hf h₂ n r) (drive (stableHeat D) T b v)

def target (hD : ValidDomain D) (f : ℝ → ℝ) (b v : ScalarField Ω) (t : ℝ≥0) :=
  stopField (liftTime (fun _ : Ω => t))
    (testField (spatialDomain D) (analyticRows D hD) f t b v)

lemma approx_read (D : Domain) (T : ℝ≥0) (b v : ScalarField Ω)
    (hf : Measurable f) (h₂ : MemLp f 2 volume) (r : ℝ) (n : ℕ) (ω : Ω) (q : Plane)
    (hs : 0 < q.1.toNNReal) :
    slice (approx D T b v hf h₂ r n) ω q =
      (slice b ω q * slice v ω q) *
        ⟪tube T hf h₂ n r,(stableHeat D).atom T q.1.toNNReal q.2⟫ := by
  simp only [slice,approx,coord,drive,if_pos hs,inner_smul_right]

lemma target_read (hD : ValidDomain D) (f : ℝ → ℝ) (b v : ScalarField Ω)
    (t : ℝ≥0) (ω : Ω) (q : Plane) (hs : 0 < q.1.toNNReal) :
    slice (target hD f b v t) ω q =
      (slice b ω q * slice v ω q) *
        propTest (spatialDomain D) (analyticRows D hD) f t q.1.toNNReal q.2 := by
  by_cases h : q.1.toNNReal ≤ t
  · simp only [slice,target,stopField,liftTime,WithTop.coe_le_coe,hs,h,and_self,if_true,testField]
    exact mul_comm _ _
  · simp only [slice,target,stopField,liftTime,WithTop.coe_le_coe,h,and_false,if_false]
    rw [propTest,if_neg (not_le.mp h).ne',if_neg (not_le.mp h).not_gt,mul_zero]

lemma approx_bound (hD : ValidDomain D) (T : ℝ≥0) (hf : Measurable f)
    (h₂ : MemLp f 2 volume) (hm : ∀ z, ‖f z‖ ≤ M)
    (hb : Multiplier F (spatialDomain D) b L) (v : ScalarField Ω)
    (r : ℝ) (n : ℕ) (ω : Ω) (q : Plane) :
    ‖slice (approx D T b v hf h₂ r n-target hD f b v r.toNNReal) ω q‖ ≤
      ((M+M)*L) * ‖slice v ω q‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hL := hb.nonneg
  change ‖slice (approx D T b v hf h₂ r n) ω q - slice (target hD f b v r.toNNReal) ω q‖ ≤ _
  by_cases hs : 0 < q.1.toNNReal
  · rw [approx_read D T b v hf h₂ r n ω q hs,target_read hD f b v _ ω q hs,← mul_sub,
      norm_mul,norm_mul]
    have h1 : ‖slice b ω q‖ ≤ L := hb.bound _ _ _
    have h2 := (norm_sub_le _ _).trans (add_le_add (tube_bound hD hf h₂ hm T n r q)
      (test_bound (analyticRows_dom D hD) (spatialDomain_meas D) hm r.toNNReal q.1.toNNReal q.2))
    exact (mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
      (mul_nonneg hL (norm_nonneg _))).trans_eq (by ring)
  · simp only [slice,approx,coord,drive,target,stopField,hs,false_and,if_false,inner_zero_right,
      sub_zero,norm_zero]
    positivity

theorem kernel_to_input (hD : ValidDomain D)
    (hb : Multiplier F (spatialDomain D) b L) (hv : Group16Stop.FieldL2 P F T v)
    (hfin : sq P T v ≠ ∞) (hf : Measurable f) (h₂ : MemLp f 2 volume)
    (hm : ∀ z, ‖f z‖ ≤ M) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      Tendsto (fun n => sq P T (approx D T b v hf h₂ r n - target hD f b v r.toNNReal))
        atTop (𝓝 0) := by
  filter_upwards [kernel_average hD T hf h₂] with r hr
  have hu : Group16Stop.FieldL2 P F T (target hD f b v r.toNNReal) :=
    stop_l2 (σ:=fun _ : Ω => r.toNNReal)
      (test_input (analyticRows_dom D hD) (spatialDomain_meas D) hf hm r.toNNReal hb hv)
      (isStoppingTime_const F r.toNNReal)
  refine input_second hv hfin (fun n =>
    (hv.drive_input (stableHeat D) hb).coord_mem (tube T hf h₂ n r)) hu
    (approx_bound hD T hf h₂ hm hb v r) ?_
  filter_upwards [hr,input_time T r] with q hq hs ω
  have hp := Real.toNNReal_pos.mpr hs.1
  have hn (n : ℕ) := approx_read D T b v hf h₂ r n ω q hp
  simp_rw [hn,target_read hD f b v r.toNNReal ω q hp]
  exact tendsto_const_nhds.mul hq

theorem same_scalar (B : Integral P F T) (ha : ScalarAdapted B) (hvar : B.a = 2)
    (hD : ValidDomain D) (hb : Multiplier F (spatialDomain D) b L)
    (hv : Group16Stop.FieldL2 P F T v) (hfin : sq P T v ≠ ∞)
    (hf : Measurable f) (h₂ : MemLp f 2 volume) (hm : ∀ z, ‖f z‖ ≤ M) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      TendstoInMeasure P (fun n => B.scalar (approx D T b v hf h₂ r n) T) atTop
        (B.scalar (target hD f b v r.toNNReal) T) := by
  filter_upwards [kernel_to_input hD hb hv hfin hf h₂ hm] with r hr
  exact scalar_same B ha hvar (V:=approx D T b v hf h₂ r)
    (fun n => (hv.drive_input (stableHeat D) hb).coord_mem (tube T hf h₂ n r))
    (stop_l2 (σ:=fun _ : Ω => r.toNNReal)
      (test_input (analyticRows_dom D hD) (spatialDomain_meas D) hf hm r.toNNReal hb hv)
      (isStoppingTime_const F r.toNNReal)) hr

/- Differentiate the jointly measurable field itself. The only input
   about the vector representative is its pathwise space-time equality
   with this field, exactly as supplied by Past.field_eq. -/
lemma trace_rows (hv : Group16Stop.FieldL2 P F T v) (hf : Measurable f)
    (h₂ : MemLp f 2 volume) :
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      traceF T f (slice v ω) r = ⟪h₂.toLp _,asRow (v r.toNNReal ω)⟫ := by
  have hp : Tail.Pred F v := hv.pred
  have hm : Measurable (fun p : Ω × ℝ => asRow (v p.2.toNNReal p.1)) := by
    apply AnyRank.Caps.asRow_meas (v:=fun p : Ω × ℝ => v p.2.toNNReal p.1)
    exact hp.meas.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hl := trace_meas (T:=T) (g:=slice v) hf hp.meas
  have hr : Measurable (fun p : Ω × ℝ => ⟪h₂.toLp _,asRow (v p.2.toNNReal p.1)⟫) :=
    hm.const_inner (𝕜:=ℝ) (c:=h₂.toLp _)
  apply (Measure.ae_ae_comm (p:=fun ω (r : ℝ) =>
    traceF T f (slice v ω) r = ⟪h₂.toLp _,asRow (v r.toNNReal ω)⟫)
    (measurableSet_eq_fun hl hr)).mp
  filter_upwards [hv.mem] with ω hw
  filter_upwards [SpatialInput.rows_ae hp hw,ae_restrict_mem measurableSet_Ioc] with r h hmem
  rw [traceF,show asRow (v r.toNNReal ω) = h.toLp _ from asRow_eq h.coeFn_toLp,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h₂.coeFn_toLp,h.coeFn_toLp] with y hy hv'
  simp only [stripF,indicator_of_mem hmem,mul_one,slice,Real.inner_apply,hy,hv',mul_comm]

theorem scalar_differentiation (B : Integral P F T) (ha : ScalarAdapted B)
    (hb : Multiplier F (spatialDomain D) b L) (hv : Group16Stop.FieldL2 P F T v)
    (hf : Measurable f) (h₂ : MemLp f 2 volume) :
    let Z := Past.field B (stableHeat D) b v
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ∀ᵐ ω ∂P,
      Tendsto (fun n => B.scalar (approx D T b v hf h₂ r n) T ω)
        atTop (𝓝 ⟪h₂.toLp _,asRow (Z r.toNNReal ω)⟫) := by
  intro Z
  have hz : Group16Stop.FieldL2 P F T Z := Past.field_maps B (stableHeat D) b v hb hv ha
  have he := Past.field_eq B (stableHeat D) b v hb hv
  have hmeas : Tail.Pred F Z := hz.pred
  have hi : ∀ᵐ ω ∂P, Integrable (traceF T f (slice Z ω)) :=
    he.mono fun _ h => trace_integrable hf h₂ h
  have hd := diff_param (g:=fun ω => traceF T f (slice Z ω))
    (trace_meas (T:=T) (g:=slice Z) hf hmeas.meas) hi
  filter_upwards [ae_restrict_of_ae hd,trace_rows hz hf h₂] with r hr hrow
  have ht (n : ℕ) := B.test _ (hv.drive_input (stableHeat D) hb) (tube T hf h₂ n r)
  filter_upwards [hr,hrow,he,ae_all_iff.mpr ht] with ω hw hx heq htest
  rw [← hx]
  exact hw.congr' (Eventually.of_forall fun n => (tube_read hf h₂ n r heq).symm.trans (htest n))

end Row25
open Row25
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

/-- The fixed test is read from the actual predictable version and from
    the same projected white noise at the observation time. -/
theorem pastRows (a : Frame) (W : WhiteNoise P F) : PastRows a W := by
  intro T D hD L b v hb hv hfin f M hf hm h₂ B
  have hs := SpatialInput.spec a W T
  have ha : ScalarAdapted B := hs.adapt
  have hk := same_scalar B ha hs.variance hD hb hv hfin hf h₂ hm
  have hl := scalar_differentiation B ha hb hv hf h₂
  filter_upwards [hk,hl,ae_restrict_mem measurableSet_Ioc] with r hk' hl' hr
  have ht : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have hu := test_input (analyticRows_dom D hD) (spatialDomain_meas D) hf hm r.toNNReal hb hv
  have stop := B.stop _ hu (fun _ => r.toNNReal) (isStoppingTime_const F r.toNNReal) (fun _ => ht)
  obtain ⟨k,hk₀,hk₁⟩ := hk'.exists_seq_tendsto_ae
  filter_upwards [hl',hk₁,stop] with ω hω hχω hstop
  exact (tendsto_nhds_unique (hω.comp hk₀.tendsto_atTop) hχω).trans hstop

end OrderChain.StabilityB.Bridge
