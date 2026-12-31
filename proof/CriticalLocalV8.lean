import CriticalWitnessV8

open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section

namespace CriticalGeometry.V8Critical
open CriticalGeometry.DF5
open Unified.Local17.Physical (FM Law powerIndex actualLaw realizedHeat)
open Unified.Local16.ClockRoot (Driver)
open Unified.Local16.RootAux (Admissible)
open Unified.Local17
open Unified.DotTakeover.BoxTail (Kbox SpectralExtension)
open SHEClosed.Actual.Regularity

universe w z v q

set_option maxHeartbeats 1100000

variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FM} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {K : Law} {Φ : FM → ℝ}

theorem Witness.dom (H : Witness K k σ Φ) : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν :=
  DotTakeover.BoxTail.norm_bound_from_spectral H.zero H.nonneg H.norm

/-- Recover the unit bound at a particular width without imposing any
constant uniformity in D beyond the original spectral estimate. -/
theorem Witness.quarter (H : Witness K k σ Φ) {D : ℝ} (hd : 128 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ unitWeight K k σ D (1/4) C := by
  obtain ⟨C,hc,f⟩ := H.family D hd
  exact ⟨C,hc,fun b hb hb' ν => f (1/4) (by constructor <;> norm_num)
    8 (by constructor <;> norm_num) b ⟨hb,hb'⟩ ν⟩

/-- For terminal times bounded away from zero the elementary initial
mass bound is uniform in both time and centre. -/
theorem initial_le {a T D : ℝ} (ha : 0 < a) (ht : a ≤ T)
    (hk : 0 ≤ k) (hd : 0 < D) (μ : FM) (x : ℝ) :
    wide D (focus T k x μ) ≤ startBound μ k a D (1/4) := by
  have ht' := ha.trans_le ht
  refine (startPowerBound μ k x ht' hd (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  unfold startBound
  have pk := heatKernel_nonneg D 0
  have pm : 0 ≤ (μ : Measure ℝ).real univ := measureReal_nonneg
  exact Real.rpow_le_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht'.le _) pm) pk)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ha ht (by linarith)) pm) pk) (by norm_num)

/-- Use the actual deterministic marginal at time T-h, also at T = h,
and bound the resulting power by h^σ on a positive interval. -/
theorem quarter_window (data : realizedHeat K α μ P F X u)
    (zoom : zoomKernel K k) (hk : 0 ≤ k) (hr : 0 ≤ σ)
    {D a b C : ℝ} (hd : 128 ≤ D) (ha : 0 < a)
    (hc : 0 < C) (est : unitWeight K k σ D (1/4) C) :
    ∃ B : ℝ, 0 < B ∧ weightInput P X k σ D a b B := by
  let M := startBound μ k a 128 (1/4) + startBound μ k a D (1/4)
  have Hd : 0 < D := by linarith
  have mp : 0 ≤ M := by
    have pm : 0 ≤ (μ : Measure ℝ).real univ := measureReal_nonneg
    have p₁ := heatKernel_nonneg 128 0
    have p₂ := heatKernel_nonneg D 0
    unfold M startBound
    positivity
  refine ⟨C / a^σ * M + 1,by positivity,?_⟩
  intro T hT h hh le x
  have ht := ha.trans_le hT.1
  have mw : Measurable (wide D) := weightMeas Hd (1/4)
  have i : Integrable (atZoom (wide D) X k h T x) P :=
    weightObservation data.1.adapted data.1.initial data.2.2.2 Hd
      (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) hh k T x
  have read : (∫ w, atZoom (wide D) X k h T x w ∂P) =
      unitQ K k (h/T) (wide D) (focus T k x μ) := by
    rw [← scaledRead zoom mw hh le,← data.2.1 (T-h).toNNReal]
    exact (integral_map (data.1.adapted.measurable (i := (T-h).toNNReal)).aemeasurable
      (mw.comp (focusMeas h k x)).aestronglyMeasurable).symm
  refine ⟨i,?_⟩
  rw [read]
  have ratio := div_pos hh ht
  have bnd : wide 128 (focus T k x μ) + wide D (focus T k x μ) ≤ M :=
    add_le_add (initial_le ha hT.1 hk (by norm_num) μ x) (initial_le ha hT.1 hk Hd μ x)
  refine (est _ ratio ((div_le_one ht).mpr le) _).trans ?_
  change C * (h/T)^σ * (wide 128 (focus T k x μ) + wide D (focus T k x μ)) ≤ _
  rw [Real.div_rpow hh.le ht.le]
  have tiny := Real.rpow_nonneg hh.le σ
  have high : h^σ / T^σ ≤ h^σ / a^σ :=
    div_le_div_of_nonneg_left tiny (Real.rpow_pos_of_pos ha _)
      (Real.rpow_le_rpow ha.le hT.1 hr)
  calc
    _ ≤ C * (h^σ / a^σ) * M :=
      (mul_le_mul_of_nonneg_left bnd (by positivity : 0 ≤ C * (h^σ / T^σ))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left high hc.le) mp)
    _ = C / a^σ * M * h^σ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) tiny

/-- Actual restart and wide estimates for the same solution. Neither is
an independent input to the common-noise uniqueness theorem. -/
theorem marginal (law : actualLaw.{z} K α γ) (data : realizedHeat K α μ P F X u)
    (H : Witness K (powerIndex α γ) σ Φ) :
    restartInput P F Φ X (powerIndex α γ) σ ∧ weightFamily P X (powerIndex α γ) σ := by
  have zoom : zoomKernel K (powerIndex α γ) := Physical.actual_scaling law
  constructor
  · intro h l x hh hl
    have le : h ≤ 402 * h := by linarith
    have hi := dominatedObservation data.1.adapted data.1.initial data.2.2.2
      H.measurable H.dom hh (powerIndex α γ) l x
    have ce := zoomConditional data.1.adapted data.2.2.1 zoom H.measurable hh le hl x hi
    have rat : h / (402*h) ∈ Ioc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one (by positivity)).mpr le⟩
    exact ce.mono fun _ hw => hw.trans (H.eigen _ rat _)
  · intro a b D ha _ hd
    obtain ⟨C,hc,est⟩ := H.quarter hd
    exact quarter_window data zoom (le_trans (by norm_num) (Physical.power_half law))
      H.range.1.le hd ha hc est

/-- Pass the exact a.s. pointwise local statement to every usable
joint version. The sequence and all constants remain the original ones. -/
theorem local_at_versions [F.IsRightContinuous] [F.IsComplete P] {d : Driver P F α}
    (px : Driven d γ μ X u) (py : Driven d γ μ Y v)
    (hl : LocalError.{w} α γ Φ σ)
    {E : ℕ → ℝ → ℝ → Ω → ℝ} (ei : errorInput P F X Y u v (powerIndex α γ) E) :
    localInput P F Φ X Y (powerIndex α γ) σ E := by
  intro ε he
  obtain ⟨C,p⟩ := hl ε he
  refine ⟨C,fun n => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,(ei n).2] with s hs es
  filter_upwards [es] with x ex
  have t := p d px py (scale n) ⟨scalePos n,pow_le_one₀ (by norm_num) (by norm_num)⟩ s x hs
  filter_upwards [ex,t] with w ew hw
  rw [ew]
  exact hw.2


/-- Apply the verified area identity on [τ,T+2] and transport its
difference back to [τ,T]. This is the only use of defect decay here. -/
theorem integrate_at_witness (law : actualLaw.{z} K α γ)
    (H : Witness K (powerIndex α γ) σ Φ) (hl : LocalError.{w} α γ Φ σ) :
    Integrated.{w} α γ σ := by
  intro μ hμ S mS Q p G r c d A B f g x y
  have ax := realization law hμ x
  have ay := realization law hμ y
  obtain ⟨rx,wx⟩ := marginal law ax H
  obtain ⟨ry,wy⟩ := marginal law ay H
  obtain ⟨E,ei⟩ := error_sequence ax.1 ay.1 (powerIndex α γ)
  have le := local_at_versions x y hl ei
  apply (integrated_iff ei).mpr
  intro τ T hτ lt
  obtain ⟨_,_,ix⟩ := wx τ (T+2) 128 hτ (by linarith) le_rfl
  obtain ⟨_,_,iy⟩ := wy τ (T+2) 128 hτ (by linarith) le_rfl
  obtain ⟨N,ib,pos,mono,tel⟩ :=
    areaSequence ax.1 ay.1 H.measurable H.dom rx ry hτ ix iy
  let L := stepLoss Q G Φ A B (powerIndex α γ) σ
  let loss := fun n s => ∫ x, weight x * L n s x
  obtain ⟨M,hm,hp,transport⟩ :=
    defectTransport (ρ := σ) (D := loss) lt.le ib pos mono tel
  have il := lossTransportIntegrable (ρ := σ) (L := loss) lt ib tel
  obtain ⟨C,hc,est⟩ :=
    windowBounds ax.1 ay.1 H.measurable H.dom rx ry wx wy ei le hτ lt
  suffices both : (∀ᶠ n in atTop, IntegrableOn (spatialError Q E n) (Icc τ T)) ∧
      Tendsto (fun n => (∫ s in Icc τ T, spatialError Q E n s) / scale n ^ σ) atTop (𝓝 0)
    from both.2
  refine spatialToTime (D := L) hc hm hp transport ?_
  intro ε he
  obtain ⟨D,bound⟩ := est ε he
  refine ⟨D,?_⟩
  filter_upwards [il,bound] with n i hn
  obtain ⟨m₁,m₂⟩ := positiveMeasurable ei n
  exact ⟨i,m₁.aestronglyMeasurable,
    hn.mono (fun s hs => ⟨hs.1,(m₂ s).aestronglyMeasurable,hs.2.2⟩)⟩

theorem integrated_of_local (hl : LocalLemma.{w,z} α γ) : IntegratedLemma.{w,z} α γ :=
  fun K law σ Φ H => integrate_at_witness law H (hl K law σ Φ H)

/-- A fixed actual witness suffices. Its local estimate is for the
*same* Φ and σ. In particular no estimate for a second witness is used. -/
theorem critical_at_witness (law : actualLaw.{z} K α γ)
    (H : Witness K (powerIndex α γ) σ Φ) (hl : LocalError.{w} α γ Φ σ)
    (_range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} α γ ρ)
    (_boundary : BoundaryExponent.{q} α γ ρ) (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  unique_of_probe law H.probe (integrate_at_witness law H hl) ret threshold

/-- The same literal conclusion, with integrated-error itself discharged
from the spectral witness and the preceding local-error lemma. -/
theorem critical_from_local (ha : Admissible α γ)
    (spec : Spectral.{z} α γ) (hl : LocalLemma.{w,z} α γ)
    (range : ρ ∈ Ioo (0:ℝ) (1/2)) (ret : ReturnExponent.{v} α γ ρ)
    (boundary : BoundaryExponent.{q} α γ ρ) (threshold : 1 ≤ powerIndex α γ + ρ) :
    ∀ μ : FM, μ ≠ 0 → PathwiseUnique.{w} α γ μ :=
  critical ha spec (integrated_of_local hl) range ret boundary threshold

end CriticalGeometry.V8Critical
