import CMStableInput

/-! Selection on the stable prescribed input law. The successful
event uses the real one-sided difference, while the inverse acts by
the genuine involution. On the image the density is exactly one. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {α : Index}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}
open SHEClosed.Actual.Tight
open DotCM.Mix (raw4 raw4_meas raw4_ok profile profile_closed fourth cond_sum)

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z)
open DotCM.Mix (restore restore_mass restored_raw restore_focus sourceDiagnostics
  read_source outputBound originalZoom originalZoom_time)

open Unified.Local17.Zoom.Jump (markUnit)
variable {γ : ℝ} {b : Strong.Fixed α.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ} {s : ℝ≥0} {x c : ℝ}


def win (w : MarkedData → ℝ) (X : MarkedData → Strong.State)
    (L : Set MarkedData) (T : MarkedData → MarkedData) (h k x C δ A B : ℝ) :=
  let Y := X ∘ oneWay L T
  let Δ := delta w X Y
  good (normMass h (k+1/2) Δ) (normFourth h (k+1/2) x Δ) (failed h x k C X Δ) δ A B ∩
    {z | w (T z) = w z}

structure Success (ρ : Measure MarkedData) (w : MarkedData → ℝ)
    (X : MarkedData → Strong.State) (s h : ℝ≥0)
    (L : Set MarkedData) (T : MarkedData → MarkedData) (k x C δ A B p : ℝ) : Prop where
  known : MeasurableSet[markPast N (s+h)] (win w X L T h k x C δ A B)
  image_known : MeasurableSet[markPast N (s+h)] (T ⁻¹' win w X L T h k x C δ A B)
  single : win w X L T h k x C δ A B ⊆ L
  prob : ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
    p ≤ P[ticket N (win w X L T h k x C δ A B) | F s] ω
  image :
    let S := win w X L T h k x C δ A B
    let V := T ⁻¹' S
    let G := V.indicator (fun _ => (1:ℝ))
    Set.InjOn T S ∧ V = T '' S ∧ Measurable G ∧ (∀ z, 0 ≤ G z) ∧
    (∀ z ∉ V, G z = 0) ∧ (∀ z ∈ V, G z = 1) ∧
    ∀ d : MarkedData → ℝ, Measurable d → (∃ b, ∀ z, ‖d z‖ ≤ b) →
      Integrable (S.indicator (d ∘ T)) ρ ∧ Integrable (fun z => G z * d z) ρ ∧
      (∫ z, S.indicator (d ∘ T) z ∂ρ) = ∫ z, G z * d z ∂ρ
  bounds : ∀ z ∈ win w X L T h k x C δ A B,
    w (T z) = w z ∧
    let η := (X (T z)).toMeasure - (X z).toMeasure
    0 < w z ∧ (X z).toMeasure ≤ (X (T z)).toMeasure ∧
      η + (X z).toMeasure = (X (T z)).toMeasure ∧
      0 < η.real univ ∧ (h:ℝ)^(k+1/2)*δ ≤ η.real univ ∧ η.real univ ≤ (h:ℝ)^(k+1/2)*A ∧
      Integrable (fun y => |y-x|^4) η ∧
      (η.real univ)⁻¹ * fourth x η ≤ (B/δ)*(h:ℝ)^2 ∧ X z ∈ profile h x k C

set_option maxHeartbeats 3300000 in
theorem stable_from_estimates (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mw : Measurable[markPast N s] w) {L : Set MarkedData} {T : MarkedData → MarkedData}
    (pr : Prepared N ρ r μ w s hh x hc L T)
    (k C : ℝ) {c₀ D q δ A B ε p : ℝ}
    (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hq : 1 < q)
    (hb : δ + (A^(q-1))⁻¹*D + A/B*D + A*ε + A*p ≤ c₀) :
    let X := atState r μ (s+h)
    let Δ := delta w X (X ∘ oneWay L T)
    terminalEstimates N s w (normMass h (k+1/2) Δ) (normFourth h (k+1/2) x Δ)
      (failed h x k C X Δ) c₀ D q ε → Success N ρ w X s h L T k x C δ A B p := by
  intro X Δ est
  let M := normMass h (k+1/2) Δ
  let J := normFourth h (k+1/2) x Δ
  let H := failed h x k C X Δ
  let U := good M J H δ A B
  let S := win w X L T h k x C δ A B
  have ht : 0 < (h:ℝ) := hh
  have mx := state_known N ha hr μ (s+h)
  have my : @Measurable _ _ (markPast N (s+h)) (markPast N (s+h)) (oneWay L T) :=
    Measurable.ite pr.low_known (pr.causal _) measurable_id
  have hw := mw.mono (markPast_mono N (show s ≤ s+h from le_self_add)) le_rfl
  have md : Measurable[markPast N (s+h)] Δ := delta_meas hw mx (mx.comp my)
  obtain ⟨mM,mJ,mH⟩ := diagnostics ht (k+1/2) x k C mx md
  have mU := good_meas mM mJ mH δ A B
  have mS : MeasurableSet[markPast N (s+h)] S :=
    mU.inter (measurableSet_eq_fun (hw.comp (pr.causal _)) hw)
  have sub : S ⊆ L := fun _ hz => success_low hh hδ hz.1
  refine ⟨mS,pr.causal _ mS,sub,?_,branch_law pr.inverse pr.law ((markPast_le N _) _ mS),?_⟩
  · have h0 : ∀ᵐ z ∂P.map (fullArray N .all), 0 ≤ M z ∧ 0 ≤ J z := by
      filter_upwards with z
      exact ⟨div_nonneg measureReal_nonneg (by positivity),div_nonneg ENNReal.toReal_nonneg
        (by positivity)⟩
    obtain ⟨hi,hj,hl,hu⟩ := est
    have prob := success_probability N hδ hA hB hq hb
      (mM.mono (markPast_le N _) le_rfl) (mJ.mono (markPast_le N _) le_rfl)
      (markPast_le N _ _ mH) h0 hi hj hl hu
    have wt := pr.weight
    rw [← pr.original.map_eq] at wt
    have e : ticket N S =ᵐ[P] ticket N U := by
      filter_upwards [ae_of_ae_map pr.original.measurable.aemeasurable wt] with ω hω
      simp only [ticket,S,win,indicator,mem_preimage,mem_inter_iff,mem_ofPred,hω,and_true]
      rfl
    filter_upwards [prob,condExp_congr_ae (m:=F s) e] with ω h1 h2 h3
    exact (h1 h3).trans_eq h2.symm
  · intro z hz
    refine ⟨hz.2,?_⟩
    have h1 := selected ht hδ hB.le A (k+1/2) x k C w X (X ∘ oneWay L T) z hz.1
    simpa only [Function.comp_apply,oneWay,ite_eq_left (sub hz)] using h1

end DotCM.Gate
#check @DotCM.Gate.stable_from_estimates
#print axioms DotCM.Gate.stable_from_estimates
