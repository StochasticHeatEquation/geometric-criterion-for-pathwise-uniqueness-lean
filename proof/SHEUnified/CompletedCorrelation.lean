import SHEUnified.R3.Compensation
import Unified.Theory14.UsualSource
import Unified.Theory14.StoppedBridge

open MeasureTheory ProbabilityTheory Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Source.Lift
open scoped NNReal ENNReal

namespace SHEUnified

/-- The choice of a safe layer and the construction of an interlacing path
do not require the sample space of the stopped process to be standard Borel. -/
theorem safe_terminal_path {Ω : Type} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {D : Finset ℤ} (L : Model D) {T : ℝ≥0} (hT : 0 < T)
    (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i)
    (N : ℤ → Ω → Measure Raw) (H : SitePRM P L T (positive N))
    (hN : ∀ i ∈ D, Unified.Theory13.HasCompensator P F (Unified.Theory13.clock T)
      (L.κ.restrict (Set.Ici L.ε)) (N i))
    (C : Unified.Theory13.Stops P F T D L.l L.α L.ε L.κ L.e f N)
    (init : ∀ n, ∀ᵐ ω ∂P, ∀ i ∈ D, C.x n (0,ω) i = f i)
    (eqn : ∀ n, ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < C.τ n ω →
      Coordinates L T N (C.τ n) (C.x n) (C.u n) ω) :
    ∃ W : Ω → Vec D, Measurable W ∧
      (∀ᵐ ω ∂P, ∀ n, (T : WithTop ℝ≥0) < C.τ n ω → W ω = pack D (C.x n (T,ω))) ∧
      Integrable (fun ω => mass L (ext0 (W ω))) P ∧
      (∫ ω, mass L (ext0 (W ω)) ∂P) ≤ mass L f ∧
      ∀ᵐ ω ∂P, ∃ p : Unified.Theory14.Path (scheme L) (pack D f) (T : ℝ) time
        (flow L) (points D (positive N) ω), W ω = p.state T := by
  obtain ⟨_, _, Z, _, _, hi, hmean, hz⟩ :=
    Unified.Theory13.localize L.hl L.hα L.hε L.binary hf L.moment hN C
  have loc : Localized L P T f N C.τ C.x C.u Z := ⟨hi,hmean,hz⟩
  obtain ⟨hiZ,meanZ,ha⟩ := loc
  have safe : ∀ᵐ ω ∂P, ∃ n, (T : WithTop ℝ≥0) < C.τ n ω := by
    filter_upwards [ha] with ω h
    exact ⟨h.choose,h.choose_spec.1⟩
  obtain ⟨W,mw,hw⟩ := terminal_version (D := D) C.τ C.x
    (fun n i h => (C.adapted n T i h).mono (F.le T) le_rfl) safe C.consistent
  have he : (fun ω => mass L (ext0 (W ω))) =ᵐ[P] Z := by
    filter_upwards [ha,hw] with ω h hw'
    obtain ⟨n,hn,he,_⟩ := h
    rw [he,hw' n hn,mass,mass]
    apply congrArg (L.l * ·)
    apply Finset.sum_congr rfl
    intro i hi
    rw [pack_ext0 (C.before n ω T hn).1,ite_eq_left hi]
  refine ⟨W,mw,hw,hiZ.congr he.symm,(integral_congr_ae he).trans_le meanZ,?_⟩
  filter_upwards [ha,hw,H.legal_ae,ae_all_iff.mpr eqn,ae_all_iff.mpr init,
    ae_all_iff.mpr C.changes] with ω h hw' legal hh h0 hc
  obtain ⟨n,hn,_,hfin⟩ := h
  have pos (r : ℝ≥0) (hr : (r : WithTop ℝ≥0) < C.τ n ω) := (C.before n ω r hr).1
  have ch : changes L N (C.τ n) (C.x n) (C.u n) ω := hc n
  have dyn := (hh n hn).positive_axis.dynamics hn legal pos (C.left n ω) ch.positive_axis
  have hu := pre_positive hn pos (C.left n ω)
  have hfin' : (arrivals L (positive N) (C.τ n) (C.u n) ω).Finite := by
    rwa [arrivals_positive]
  have fin := taken_of_localization hn hfin' hu
  have hinit : pack D (C.x n (0,ω)) = pack D f := by
    funext j
    obtain ⟨i,rfl⟩ := (D.orderIsoOfFin rfl).symm.surjective j
    have ht : (↑(0 : ℝ≥0) : WithTop ℝ≥0) < C.τ n ω :=
      (WithTop.coe_le_coe.mpr hT.le).trans_lt hn
    exact NNReal.coe_injective ((pack_site (pos 0 ht) i).trans
      ((h0 n i i.property).trans (pack_site hf i).symm))
  rw [hinit] at dyn
  refine ⟨dyn.interlaces.path fin,?_⟩
  change W ω = sample D (C.x n) ω (T : ℝ)
  simpa [sample] using hw' n hn

/-- Descent is needed only for the terminal vector. The stops and the
predictable integrands stay on the usual completion throughout. -/
theorem completed_source_correlation {D : Finset ℤ} (L : Model D) {T : ℝ≥0} (hT : 0 < T)
    (f : ℤ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i)
    (C : Unified.Theory13.Stops (prob D (fullIntensity L T))
      (usual (prob D (fullIntensity L T))
        (recorded (projection_preserving D (fullIntensity L T)).measurable))
      T D L.l L.α L.ε L.κ L.e f (driver (projection D (fullIntensity L T))))
    (init : ∀ n, ∀ᵐ ω ∂prob D (fullIntensity L T), ∀ i ∈ D, C.x n (0,ω) i = f i)
    (eqn : ∀ n, ∀ᵐ ω ∂prob D (fullIntensity L T), (T : WithTop ℝ≥0) < C.τ n ω →
      Coordinates L T (driver (projection D (fullIntensity L T))) (C.τ n) (C.x n) (C.u n) ω) :
    let δ := fullIntensity L T
    let P := Source.law D δ
    ∃ Y : Source.Space D → ℤ → ℝ, Measurable Y ∧ (∀ z i, 0 ≤ Y z i) ∧
      (∀ᵐ ω ∂prob D δ, ∀ n, (T : WithTop ℝ≥0) < C.τ n ω → ∀ i ∈ D,
        Y (projection D δ ω) i = C.x n (T,ω) i) ∧
      Integrable (fun z => mass L (Y z)) P ∧
      (∫ z, mass L (Y z) ∂P) ≤ mass L f ∧
      ∀ x y : ℤ → ℝ, (∀ i ∈ D, 0 ≤ x i) → (∀ i ∈ D, 0 ≤ y i) →
        0 ≤ covariance (fun z => laplace L x (Y z)) (fun z => laplace L y (Y z)) P ∧
        (∫ z, laplace L x (Y z) ∂P) * (∫ z, laplace L y (Y z) ∂P) ≤
          ∫ z, laplace L (x+y) (Y z) ∂P := by
  let δ := fullIntensity L T
  let P := Source.law D δ
  let Q := prob D δ
  let pr := projection D δ
  have hp := projection_preserving D (fullIntensity L T)
  obtain ⟨W,mw,hw,hi,hmean,hpath⟩ := safe_terminal_path
    (F := usual Q (recorded hp.measurable)) L hT f hf (driver pr) (axis_pull hp).toSite
    (R3.lift_compensator L T hp) C init eqn
  let V : Source.Space D → Vec D := fun z => W z
  have hv : NullMeasurable V P := mw
  have hv' := hv.aemeasurable
  let B := hv'.mk V
  have mb : Measurable B := hv'.measurable_mk
  have hB : ∀ᵐ ω ∂Q, B (pr ω) = W ω := hv'.ae_eq_mk.symm
  have rawpath : ∀ᵐ z ∂P, ∃ p : Unified.Theory14.Path (scheme L) (pack D f) (T : ℝ) time
      (flow L) (points D (positive (Source.noise D)) z), B z = p.state T := by
    have paths : ∀ᵐ z ∂P, ∃ p : Unified.Theory14.Path (scheme L) (pack D f) (T : ℝ) time
        (flow L) (points D (positive (Source.noise D)) z), V z = p.state T := hpath
    filter_upwards [paths,hv'.ae_eq_mk] with z hz he
    obtain ⟨p,hp⟩ := hz
    exact ⟨p,he.symm.trans hp⟩
  let Y := fun z => ext0 (B z)
  have my : Measurable Y := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i ∈ D
    · simp only [Y,ext0,dite_eq_left hi]
      exact ((measurable_pi_apply _).comp mb).coe_nnreal_real
    · simp only [Y,ext0,dite_eq_right hi]
      exact measurable_const
  have py : ∀ z i, 0 ≤ Y z i := fun _ _ => ext0_nonneg _ _
  have hm : Measurable fun z => mass L (Y z) := by
    unfold mass
    fun_prop
  have he : (fun ω => mass L (Y (pr ω))) =ᵐ[Q] fun ω => mass L (ext0 (W ω)) := by
    filter_upwards [hB] with ω hb
    exact congrArg (fun v => mass L (ext0 v)) hb
  refine ⟨Y,my,py,?_,(hp.integrable_comp hm.aestronglyMeasurable).mp (hi.congr he.symm),?_,?_⟩
  · filter_upwards [hw,hB] with ω hw' hb n hn i hi
    change ext0 (B (pr ω)) i = _
    rw [hb,hw' n hn,pack_ext0 (C.before n ω T hn).1,ite_eq_left hi]
  · rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    exact (integral_congr_ae he).trans_le hmean
  intro x y hx hy
  letI : StandardBorelSpace (Source.Space D) := Source.space_standard D
  have I := (Source.restricted L T).input
  have hc : 0 ≤ covariance (fun z => laplace L x (Y z)) (fun z => laplace L y (Y z)) P := by
    dsimp only [Y]
    simp_rw [laplace_ext L _ hx,laplace_ext L _ hy]
    exact I.path_covariance (scheme L) (pack D f) (NNReal.coe_pos.mpr hT) time
      (flow L) mb (simple I) rawpath L.hl _ _
  exact ⟨hc,laplace_product L my py hx hy hc⟩

end SHEUnified
