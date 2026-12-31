import Unified.DotTakeover.OccupationFinal
import Unified.DotTakeover.EarlyWindowFinalSupport
import Unified.Local16.HitMaxMass14
import Unified.Hit27.HitReader27
import Unified.Hit27.HitLaplace27
import Unified.Local16.StrongEveryActual
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.DotTakeover.EarlyWindow (favorable favorable_meas_state sampleTimes sampleCenters)
open Strong (Fixed track onInput)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Local16.Window05 (k massPower)
open SHEG14.FirstHit (PaperGrid meshSize samplingUnit samplingUnit_pos samplingDelta samplingEta badMassError badMassEvent)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard
set_option maxHeartbeats 1200000

def s1 (h u t : ℝ) : ℝ≥0 := (t-h+u).toNNReal
def v0 (h u t : ℝ) : ℝ≥0 := (t-h+2*u).toNNReal
def vStar (h u t : ℝ) : ℝ≥0 := v0 h u t+(2*tau u).toNNReal
def earlySet {Ω : Type*} (Y : Paths.Process Ω) (h u k H0 c0 C0 t x : ℝ) : Set Ω :=
  {w | favorable u k H0 c0 C0 x (Y (s1 h u t) w)}

def goodSet {Ω : Type*} (Y : Paths.Process Ω) (h u k bstar C1 R0 : ℝ) (Δ : ℝ≥0) (t x : ℝ) (j : ℕ) : Set Ω :=
  {w | obs (Y (sampleTime (v0 h u t) Δ j) w) (Metric.ball x (R0*Real.sqrt u)) ≤ C1*u^bstar ∧
        HeatStart.evolve (Y (sampleTime (v0 h u t) Δ j) w) (2*u) x ≤ C1*u^k}


theorem s1_le_v0 {h u t : ℝ} (hu : 0≤u) : s1 h u t ≤ v0 h u t :=
  Real.toNNReal_mono (by linarith)

theorem sample_end {h u t : ℝ} (hu : 0<u) (hsmall : u≤1/2) (h4 : 4*u≤h) (ht : t∈sampleTimes)
    {Δ : ℝ≥0} {J : ℕ} (hD : (J:ℝ)*(Δ:ℝ) ≤ tau u) :
    sampleTime (v0 h u t) Δ J ≤ 2 := by
  have hτ := Occupation.tau_le_u hu.le
  have htl : t≤3/2 := ht.2
  apply NNReal.coe_le_coe.mp
  change (v0 h u t:ℝ)+(J:ℝ)*(Δ:ℝ) ≤ 2
  have h0' : (v0 h u t:ℝ) ≤ max 0 (t-h+2*u) := by rw [v0,Real.coe_toNNReal',max_comm]
  by_cases h : 0≤t-h+2*u
  · rw [max_eq_right h] at h0'
    linarith
  · rw [max_eq_left (le_of_not_ge h)] at h0'
    have hh : u≤1/2 := hsmall
    linarith

theorem earlySet_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω}
    (hy : Adapted F Y) {h u k H0 c0 C0 t x : ℝ} (hu : 0<u) (hH : 1≤H0) :
    MeasurableSet[F (v0 h u t)] (earlySet Y h u k H0 c0 C0 t x) :=
  F.mono (s1_le_v0 hu.le) _ ((hy (s1 h u t)) (favorable_meas_state hu hH))

theorem goodSet_meas {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω}
    (hy : Adapted F Y) {h u k bstar C1 R0 : ℝ} (hu : 0<u) (Δ : ℝ≥0) (t x : ℝ) (j : ℕ) :
    MeasurableSet[F (sampleTime (v0 h u t) Δ j)] (goodSet Y h u k bstar C1 R0 Δ t x j) := by
  unfold goodSet
  exact (measurableSet_le ((obs_meas _ measurableSet_ball).comp (hy _)) measurable_const).inter
    (measurableSet_le ((ClosedWindow.heat_fixed_center (2*u) x (by positivity)).measurable.comp (hy _)) measurable_const)


theorem admissible_massPower_ge_one {α γ : ℝ} (h : RootAux.Admissible α γ) :
    1≤massPower α γ := by
  change 1≤(3-α)/(2*(α-α*γ))+1/2
  have ha : 0<α := by linarith [h.lower]
  have hden : 0<α-α*γ := by rw [show α-α*γ=α*(1-γ) by ring]; exact mul_pos ha (sub_pos.mpr h.sub)
  have hprod : 1≤α*γ := by
    have hh := mul_le_mul_of_nonneg_left h.power ha.le
    rw [show α*(1/α)=1 by field_simp] at hh
    exact hh
  have hb : (1/2:ℝ) ≤ (3-α)/(2*(α-α*γ)) := by
    apply (le_div_iff₀ (by positivity : 0<2*(α-α*γ))).mpr
    linarith [h.upper,hprod]
  linarith

theorem paper_mesh_small (g : PaperGrid) (hi : 2≤g.i) :
    (meshSize g.i:ℝ)≤1/4 := by
  unfold meshSize
  push_cast
  have ht : (4:ℝ)≤2^g.i := by
    calc 4=(2:ℝ)^2 := by norm_num
         _≤_ := pow_le_pow_right₀ (by norm_num) hi
  rw [← one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht

theorem paper_four_q (g : PaperGrid) (hD0 : 4≤g.D0) : 4*(g.q:ℝ)≤(meshSize g.i:ℝ) := by
  have hD : 0<(g.D0:ℝ) := NNReal.coe_pos.mpr (lt_of_lt_of_le (show (0:ℝ≥0)<4 by exact_mod_cast (show (0:ℝ)<4 by norm_num)) hD0)
  unfold PaperGrid.q samplingUnit
  push_cast
  rw [← mul_div_assoc,div_le_iff₀ hD,mul_comm (meshSize g.i:ℝ) (g.D0:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD0) (meshSize g.i).coe_nonneg


theorem gap_large_le_bad {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Paths.Process Ω} {m0 : ℝ}
    [IsProbabilityMeasure (Bias.law P (ratio X Y m0) 2)]
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)
    {t : ℝ≥0} (ht : t≤2) (η : ℝ) :
    (Bias.law P (ratio X Y m0) 2).real {w | η<obs (gapState X Y t w) univ} ≤ badMassError P X Y m0 η := by
  let Q := Bias.law P (ratio X Y m0) 2
  have hQP : Q≪P := withDensity_absolutelyContinuous _ _
  have hsub : {w | η<obs (gapState X Y t w) univ} ≤ᵐ[Q] badMassEvent X Y η := by
    filter_upwards [ho.filter_mono hQP.ae_le] with w hw h
    have hmass : obs (gapState X Y t w) univ = massDifference X Y w t := by
      have hEq := gap_total (X t w) (Y t w) (hw t)
      have hn : 0≤massDifference X Y w t := by
        have h' := obs_mono (X t w) (Y t w) (hw t) univ
        simpa [obs,Measure.real,← FiniteMeasure.ennreal_mass,massDifference,sub_nonneg] using h'
      change (((X t w).toMeasure-(Y t w).toMeasure) univ).toReal = _
      rw [hEq,show ((X t w).mass:ℝ)-(Y t w).mass=massDifference X Y w t from rfl,ENNReal.toReal_ofReal hn]
    exact ⟨t,ht,hmass ▸ h⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)


theorem paper_delta_eq (g : PaperGrid) (hD0 : 4≤g.D0) (a : ℝ) :
    (g.Δ a:ℝ)=((g.q:ℝ)^g.bStar)^(1/a) := by
  have hq := samplingUnit_pos g.i hD0
  unfold PaperGrid.Δ samplingDelta samplingEta
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (Real.rpow_nonneg g.q.coe_nonneg _) _)]


def innerTest (x R u b : ℝ) : ℝ → ℝ := (Metric.ball x (R*Real.sqrt u/4)).indicator (fun _ => (u^b)⁻¹)

theorem inner_payoff (x R u b : ℝ) (μ : FM) :
    Unified.Laplace30.payoff (innerTest x R u b) μ =
      laplace (u^b) (Metric.ball x (R*Real.sqrt u/4)) μ := by
  unfold Unified.Laplace30.payoff Unified.Laplace30.obs innerTest laplace obs
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,div_eq_mul_inv]
  congr 1 <;> ring

theorem inner_Fval {E : Type} [MeasurableSpace E] (Q : FM → ProbabilityMeasure (Joint E))
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : ∀ t μ, (ClosedWindow.terminal t (Q μ) : Measure FM)=K t μ)
    (t : ℝ≥0) (x R u b : ℝ) (μ : FM) :
    Fval Q t (u^b) (Metric.ball x (R*Real.sqrt u/4)) μ =
      Unified.Laplace30.value (K t) (innerTest x R u b) μ := by
  unfold Fval Unified.Laplace30.value
  rw [hK]
  exact integral_congr_ae (ae_of_all _ fun ν => (inner_payoff x R u b ν).symm)

theorem white_inner_short (B : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
    {Q : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} B.regular γ μ R → R = Q μ)
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : ∀ t μ, (ClosedWindow.terminal t (Q μ) : Measure FM)=K t μ)
    (t : ℝ≥0) (ht : 0<t) (x R : ℝ) {u b a C e : ℝ} (hu : 0<u)
    (hShort : Unified.Hit27.ShortError (K t) (innerTest x R u b) (t:ℝ) a C e) :
    ShortLaplace Q t (u^b) (Metric.ball x (R*Real.sqrt u/4)) a C e := by
  intro μ ν
  refine ⟨(white_laplace_compare B hγ huQ μ ν ht (Real.rpow_pos_of_pos hu _) measurableSet_ball).1,?_⟩
  simp_rw [inner_Fval Q K hK t x R u b]
  exact hShort μ ν

theorem marked_inner_short (δ : Stable.Index) (B : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
    {Q : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) B.regular γ μ R → R = Q μ)
    (K : ℝ≥0 → Unified.Laplace30.Terminal) (hK : ∀ t μ, (ClosedWindow.terminal t (Q μ) : Measure FM)=K t μ)
    (t : ℝ≥0) (ht : 0<t) (x R : ℝ) {u b a C e : ℝ} (hu : 0<u)
    (hShort : Unified.Hit27.ShortError (K t) (innerTest x R u b) (t:ℝ) a C e) :
    ShortLaplace Q t (u^b) (Metric.ball x (R*Real.sqrt u/4)) a C e := by
  intro μ ν
  refine ⟨(marked_laplace_compare δ B hγ huQ μ ν ht (Real.rpow_pos_of_pos hu _) measurableSet_ball).1,?_⟩
  simp_rw [inner_Fval Q K hK t x R u b]
  exact hShort μ ν


/-- For every ambient original driver and all finite starts at once, the
accepted B106 reader constructs the actual ordinary regularized terminal
law. Realized is an identity proved here, not an additional premise. -/
theorem ordinary_realized_exists {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} (ha : RootAux.Admissible α γ) (L : ClockRoot.Driver P F α) (B : Strong.Fixed α) :
    ∃ K : ℝ≥0→Unified.Laplace30.Terminal, Unified.Hit27.Realized L B γ K := by
  have h : ∀ μ : FM, ∃ (X : Paths.Process Ω) (u : Paths.Field Ω), SchemePath L B.scheme γ μ X u := by
    cases L with
    | white W =>
      obtain ⟨ρ,hρ,K,hK,f,hf,hr,he⟩ := Strong.white_on_every_input B ha
      intro μ
      let X := track (onInput f μ (whiteRecord W))
      exact ⟨X,leftDensity X,(he W).2 μ |>.1⟩
    | @marked δ D =>
      obtain ⟨ρ,hρ,K,hK,f,hf,hr,he⟩ := Strong.marked_on_every_input δ B ha
      intro μ
      let X := track (onInput f μ (fullArray D .all))
      exact ⟨X,leftDensity X,(he D).2 μ |>.1⟩
  choose X u hsol using h
  exact ⟨fun v μ => P.map (X μ v),fun μ => ⟨X μ,u μ,hsol μ,fun v => rfl⟩⟩

def ordinaryRealizedKernel {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} (ha : RootAux.Admissible α γ) (L : ClockRoot.Driver P F α) (B : Strong.Fixed α) :
    ℝ≥0→Unified.Laplace30.Terminal :=
  Classical.choose (ordinary_realized_exists ha L B)

theorem ordinary_realized_kernel {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {α γ : ℝ} (ha : RootAux.Admissible α γ) (L : ClockRoot.Driver P F α) (B : Strong.Fixed α) :
    Unified.Hit27.Realized L B γ (ordinaryRealizedKernel ha L B) :=
  Classical.choose_spec (ordinary_realized_exists ha L B)


end Unified.DotTakeover.SampleUpper
#print axioms Unified.DotTakeover.SampleUpper.sample_end
#print axioms Unified.DotTakeover.SampleUpper.earlySet_meas
#print axioms Unified.DotTakeover.SampleUpper.goodSet_meas
#print axioms Unified.DotTakeover.SampleUpper.admissible_massPower_ge_one
#print axioms Unified.DotTakeover.SampleUpper.paper_mesh_small
#print axioms Unified.DotTakeover.SampleUpper.paper_four_q
#print axioms Unified.DotTakeover.SampleUpper.gap_large_le_bad
#print axioms Unified.DotTakeover.SampleUpper.paper_delta_eq
#print axioms Unified.DotTakeover.SampleUpper.white_inner_short
#print axioms Unified.DotTakeover.SampleUpper.marked_inner_short
#print axioms Unified.DotTakeover.SampleUpper.ordinary_realized_kernel
