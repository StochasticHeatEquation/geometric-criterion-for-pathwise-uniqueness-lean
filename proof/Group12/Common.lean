import Group12.Strict

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical Unified.Theory14.StrictVisits

namespace SHEUnified.Group12
universe v
variable {K : Law} {α γ b k D : ℝ}
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}

lemma inner_cell (actual : actualLaw.{v} K α γ)
    (hX : realizedHeat K α (Cover11.translated 0) P G X u)
    (hb : b ∈ Ioo (0:ℝ) 1) (hd : 0 ≤ D)
    (upper : ∀ μ, HOne K μ ≤ D * lateV μ) (n : ℕ) (j : Fin (Cover11.number b n)) :
    P.real (Cover11.hit (terminalBoundary X) (Cover11.window b n j)) ≤
      D * readQ K focus (powerIndex α γ) (b^n) wide (Cover11.start b n j) := by
  let k := powerIndex α γ
  let x := Cover11.center b n j
  let Y := levels k b X x n
  let F := past G hb.1 hb.2
  letI : IsMarkovKernel (K 1) := atStart.markov (actual_states actual).1 1
  have hp : ∀ i, F i = G (1-b^i).toNNReal := fun _ => rfl
  have sc := actual_scaling actual
  have eq := centered_terminal hb sc hX.1.adapted hX.2.2.1 hp unitBoundary_meas
    n x (terminal_readout hX hb.1 k n j) (A := univ) MeasurableSet.univ
  rw [univ_inter,Measure.restrict_univ] at eq
  have my : Measurable Y := (focus_meas _ _ _).comp hX.1.adapted.measurable
  have hm : Measurable (fun ω => K 1 (Y ω) unitBoundary) :=
    ((K 1).measurable_coe unitBoundary_meas).comp my
  have e : P.real (Cover11.hit (terminalBoundary X) (Cover11.window b n j)) =
      ∫ ω, HOne K (Y ω) ∂P := by
    rw [Measure.real,eq]
    exact (integral_toReal hm.aemeasurable (.of_forall fun _ => measure_lt_top _ _)).symm
  have ih : Integrable (fun ω => HOne K (Y ω)) P :=
    (integrable_const (1:ℝ)).mono_nonneg ((HOne_meas K).comp my).aestronglyMeasurable
      (.of_forall fun _ => measureReal_nonneg)
      (.of_forall fun ω => (measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have h := Ratio.hpow hb n
  have iz : Integrable (fun ω => wide (Y ω)) P :=
    CriticalGeometry.weightObservation hX.1.adapted hX.1.initial hX.2.2.2
      (by norm_num : (0:ℝ) < 128)
      (show (1/4:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) h.1 k 1 x
  have zoom : (∫ ω, wide (Y ω) ∂P) =
      readQ K focus k (b^n) wide (Cover11.start b n j) := by
    have z := Theory14.boundary_zoom_read hX sc Ratio.wide_m h.1 h.2 x
    rw [div_one] at z
    change (∫ ω, wide (Y ω) ∂P) =
      readQ K focus k (b^n) wide (focus 1 k x (Cover11.translated 0)) at z
    rw [translated_focus] at z
    exact z
  rw [e]
  refine (integral_mono ih (iz.const_mul D) (fun ω => ?_)).trans_eq ?_
  · have hu := upper (Y ω)
    rw [lateV,restore_V] at hu
    exact hu
  · rw [integral_const_mul,zoom]

/-- No abstract cover parameters are assumed. The same atom solution gives
    the positive central event, the cell probabilities and the initial states. -/
theorem discrete_from_local (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    r ∈ Ico (b^(1/2:ℝ)) 1 ∧ ρ ∈ Ioc (0:ℝ) (1/2) ∧ b^ρ = r ∧
      ∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) := by
  obtain ⟨Ω,m,P,pr,G,rt,co,X,u,sol⟩ := Strict.atom_law actual
  have hX := (sol.data (Cover11.translated_ne 0) zero_lt_one).1
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨D,dp,upper⟩ := ZoomHits.actual_upper actual
  obtain ⟨_,_,tail⟩ := actual_tail26 actual
  have he (n : ℕ) (j : Fin (Cover11.number b n)) :=
    Cover11.event_common dp measureReal_nonneg
      (inner_cell actual hX bi dp.le (fun μ => (upper μ).1) n j)
  have weight (n : ℕ) (j : Fin (Cover11.number b n)) :
      wide (Cover11.start b n j) ≤ heatKernel 128 0 ^ (1/4:ℝ) := by
    rw [← restore_V]
    exact Cover11.weights b n j
  have access := ZoomAccess.actual_each actual b ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨_,hr,hρ,eq,⟨f,lim,pos,_⟩,_⟩ :=
    actual_spectral actual (tail b bi) (actual_scaling actual) hb surv sm access
      (dp.trans_le (le_max_right 4 D)) Cover11.weight_top_pos
      (Strict.central_hit actual hX) (Cover11.cover hb.1 (terminalBoundary X))
      (Cover11.num_common bi D) he weight
  exact ⟨hr,hρ,eq,f,lim,pos⟩

/-- The same exponent and the explicit normalized period average enter all
    bounds. The two remaining process inputs concern only the single ratio b.
    For a dyadic off-box ratio take b=(1/2)^10. -/
def Common (K : Law) (k b ρ : ℝ) (H : FM → ℝ) : Prop :=
  ρ ∈ Ioo (0:ℝ) (1/2) ∧ Measurable H ∧ H 0 = 0 ∧
  (∀ μ, 0 ≤ H μ ∧ H μ ≤ wide μ) ∧
  HasWeightedNorm V (fun μ => H μ.val) 1 ∧ positiveBoxes H ∧
  (∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s H μ = s ^ ρ * H μ) ∧
  (∃ R : ℝ, 0 ≤ R ∧ spectralHolder H R (1/8)) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (1/2:ℝ) 1, ∀ μ : FM,
    Integrable (fun ν => H ν ^ 2) (full K k s μ) ∧
    readQ K focus k s (fun ν => H ν ^ 2) μ ≤ C * wide μ ^ 2) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
    readQ K focus k s wide μ ≤ C * s^ρ * wide μ) ∧
  (∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ s ∈ Ioc (0:ℝ) 1,
    l * s^ρ ≤ readQ K focus k s Ratio.testJ Ratio.atom.val ∧
    readQ K focus k s Ratio.testJ Ratio.atom.val ≤ u * s^ρ) ∧
  (∃ M : ℝ, 0 < M ∧ ∀ μ ∉ region M, readQ K focus k b wide μ ≤ b^(3/2:ℝ) * wide μ) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ μ, ZoomHits.H K 1 μ ≤ C * wide μ) ∧
  (∀ L : ℝ, 0 < L → (lateBox L).Nonempty → 0 < sInf (ZoomHits.H K 1 '' lateBox L)) ∧
  ∀ c ∈ Ioo (0:ℝ) (1/16), zoomAccess K k c

theorem common_spectral (actual : actualLaw.{v} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (surv : localSurvival K (powerIndex α γ) b)
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    ∃ f, discreteLimit K k b (b^ρ) (1/8) f ∧
      let A := average (-Real.log b) (zoomOrbit (full K k) (restoreZero 0 f) ρ)
      let N := weightedNorm V (fun μ : State => A μ.val)
      0 < N ∧ Common K k b ρ (fun μ => A μ / N) := by
  let k := powerIndex α γ
  let r := radius (transition K k b)
  let ρ := Real.log r / Real.log b
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have small : b ∈ Ioo (0:ℝ) (1/16) := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨hr,hρ,eq,f,lim,pos⟩ := discrete_from_local actual hb surv sm
  obtain ⟨M,hm,off⟩ := Ratio.actual_off actual hb surv
  have gap := (exponent_of_radius bi hr.1 hr.2.le).2.2
  obtain ⟨A,ha,geom⟩ := Ratio.geometric actual bi gap lim pos hm off
  have rr : r ∈ Icc (Real.sqrt b) 1 := by rw [Real.sqrt_eq_rpow]; exact ⟨hr.1,hr.2.le⟩
  have strict := Strict.strict_actual actual bi rr hm (zero_le_one.trans ha) off geom
  have hp : ρ ∈ Ioo (0:ℝ) (1/2) := ⟨hρ.1,Strict.strict_exponent bi strict⟩
  have disc : discreteLimit K k b (b^ρ) (1/8) f := by rw [eq]; exact lim
  have powers : ∀ n : ℕ, ∀ μ, act (full K k (b^n)) wide μ ≤ A * (b^ρ)^n * wide μ := by
    rw [eq]
    exact geom
  obtain ⟨np,mh,zh,dom,norm,boxes,eig,osc,sq⟩ :=
    actual_period_holder actual small hp.1.le disc pos
  obtain ⟨_,upper,lower⟩ := ZoomHits.zoom_boundary_hits actual
  refine ⟨f,disc,np,hp,mh,zh,dom,norm,boxes,eig,osc,sq,
    Ratio.all_scales actual bi hp.1.le ha powers,
    Ratio.probe_return actual bi hp.1.le disc pos ha powers Ratio.atom,
    ⟨M,hm,fun μ hμ => ?_⟩,upper,fun L hl ne => (lower 1 le_rfl L hl ne).1,
    ZoomAccess.actual_each actual⟩
  rw [← full_read Ratio.wide_m]
  exact off μ hμ

end SHEUnified.Group12
end

#check SHEUnified.Group12.inner_cell
#print axioms SHEUnified.Group12.inner_cell
#check SHEUnified.Group12.discrete_from_local
#print axioms SHEUnified.Group12.discrete_from_local
#check SHEUnified.Group12.common_spectral
#print axioms SHEUnified.Group12.common_spectral
