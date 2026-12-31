import DS5GateUniform09
import DS5MassLaw
import CMSourceTransfer

/- Supplement for the source-moment dependency set. The main gate proof
   has no dependency on this supplement or the older source root. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed State)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group11 SHEUnified.Group11.Source
open DotCM.Mix (raw4 restored_raw restore restore_mass sourceDiagnostics
  first_moment real_reading read_source outputBound supportedBox from_moments)
open scoped NNReal ENNReal ProbabilityTheory Unified.Conv
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 2000000
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Filtration ℝ≥0 m} {Q H a K A h α γ q c C : ℝ}
    {p : Trial P F Q H a K A h} {Δ : Ω → State}
    {S : Kernel Ω Z} {Y : Paths.Process Ω} {L : ℝ≥0∞} {R : Ω → ℝ}

/-- Restrict a scalar conditional identity to the actual active event.
    The normalized source need agree with the full-input source only there. -/
theorem on_active {B : Set Ω} (mb : MeasurableSet[G 0] B)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (eq : ∀ᵐ z ∂P, z ∈ B → f z = g z) :
    ∀ᵐ z ∂P, z ∈ B → P[f | G 0] z = P[g | G 0] z := by
  have h : B.indicator f =ᵐ[P] B.indicator g := by
    filter_upwards [eq] with z hz
    by_cases hw : z ∈ B
    · rw [indicator_of_mem hw,indicator_of_mem hw,hz hw]
    rw [indicator_of_notMem hw,indicator_of_notMem hw]
  filter_upwards [condExp_congr_ae (m:=G 0) h,condExp_indicator hf mb,
    condExp_indicator hg mb] with z hz he he' hw
  rwa [he,he',indicator_of_mem hw,indicator_of_mem hw] at hz

/-- DS5.Mass.Bounds is the output shared by both source branches.
    The filtration G starts at physical time t-h. -/
theorem source_cut (hg : G 0 = F (p.t-h.toNNReal)) (hq : 1 ≤ q)
    (hi : (∫⁻ z, S z univ ^ q ∂P) ≠ ∞)
    (src : DS5.Mass.Bounds P G q c C R)
    (eq : ∀ᵐ z ∂P, 0 < p.w z → (S z).real univ = R z) :
    ∀ᵐ z ∂P, z ∈ active p →
      c ≤ (condLExp (G 0) P (fun w => S w univ) z).toReal ∧
      condLExp (G 0) P (fun w => S w univ ^ q) z ≤ ENNReal.ofReal C := by
  have mb : MeasurableSet[G 0] (active p) := by rw [hg]; exact active_meas p
  let f := fun z => S z univ
  let u := fun z => (f z).toReal
  have mf : Measurable f := S.measurable_coe MeasurableSet.univ
  have i₁ := (first_moment (F:=G) (f:=f) hq hi).1
  have e₁ : (fun z => (f z).toReal) =ᵐ[P] u := EventuallyEq.rfl
  have e₂ : (fun z => (f z ^ q).toReal) =ᵐ[P] (fun z => u z ^ q) := by
    filter_upwards with z
    simp only [u,← ENNReal.toReal_rpow]
  obtain ⟨iu,mu⟩ := real_reading (F:=G) mf i₁ e₁
  obtain ⟨iq,mq⟩ := real_reading (F:=G) (mf.pow_const q) hi e₂
  have on₁ := on_active mb iu src.1 eq
  have on₂ := on_active mb iq src.2.1 (eq.mono fun z hz hw =>
    congrArg (fun x : ℝ => x ^ q) (hz hw))
  filter_upwards [src.2.2,mu,mq,on₁,on₂,condLExp_lt_top (mΩ:=G 0) hi] with z hs hu hq' h₁ h₂ ht hw
  refine ⟨hs.1.trans_eq (hu.trans (h₁ hw)).symm,?_⟩
  have hv := (hq'.trans (h₂ hw)).trans_le hs.2
  have hn : condLExp (G 0) P (fun w => S w univ ^ q) z ≠ ∞ := by
    simpa only [lt_top_iff_ne_top] using ht
  have le := ENNReal.ofReal_le_ofReal hv
  change ENNReal.ofReal (condLExp (G 0) P (fun w => S w univ ^ q) z).toReal ≤ _ at le
  rwa [ENNReal.ofReal_toReal hn] at le

theorem fourth_eq (x : ℝ) (ν : Measure ℝ) : fourth x ν = raw4 x ν := by
  unfold fourth raw4
  apply lintegral_congr
  intro y
  rw [Real.eNorm_eq_ofReal (by positivity : 0 ≤ |y-x|^4),
      show |y-x|^4 = (y-x)^4 by rw [show 4 = 2*2 by norm_num,pow_mul,sq_abs,← pow_mul]]

theorem exit_read (hh : 0 < h)
    (scale : ∀ᵐ z ∂P, (Δ z).toMeasure = restore h a p.x (Y 1 z).toMeasure) :
    (exitMass h a Δ =ᵐ[P] fun z => (Y 1 z).toMeasure.real univ) ∧
    (exitFourth h a p.x Δ =ᵐ[P] fun z => (raw4 0 (Y 1 z).toMeasure).toReal) := by
  have ha := Real.rpow_pos_of_pos hh a
  have hu : ∀ᵐ z ∂P, exitMass h a Δ z = (Y 1 z).toMeasure.real univ := by
    filter_upwards [scale] with z hz
    rw [exitMass,total,hz,restore_mass hh,mul_div_cancel_left₀ _ ha.ne']
  have hv : ∀ᵐ z ∂P, exitFourth h a p.x Δ z = (raw4 0 (Y 1 z).toMeasure).toReal := by
    filter_upwards [scale] with z hz
    rw [exitFourth,fourth_eq,hz,restored_raw hh,ENNReal.toReal_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal (sq_nonneg h)]
    field_simp
  exact ⟨hu,hv⟩

/-- All scalar tests are available by the physical end time. The
    response is evaluated at the actual endpoint, including jumps. -/
theorem snapshot_of_restore (hh : 0 < h) (endTime : G 1 ≤ F p.t)
    (hy : Measurable[G 1] (Y 1))
    (scale : ∀ᵐ z ∂P, (Δ z).toMeasure = restore h a p.x (Y 1 z).toMeasure) :
    Snapshot p Δ := by
  have mm : Measurable[F p.t] (fun z => (Y 1 z).toMeasure) :=
    measurable_subtypeVal.comp (hy.mono endTime le_rfl)
  exact ⟨fun z => (Y 1 z).toMeasure.real univ,
    fun z => (raw4 0 (Y 1 z).toMeasure).toReal,
    ((Measure.measurable_coe MeasurableSet.univ).comp mm).ennreal_toReal,
    ((DotCM.Mix.raw4_meas 0).comp mm).ennreal_toReal,
    exit_read (Y:=Y) (p:=p) hh scale⟩

/-- The same terminal differences in physical and normalized units.
    This is common to the Gaussian and the single-mark edit. -/
theorem statistics_of_source (hg : G 0 = F (p.t-h.toNNReal))
    (hh : 0 < h) (hq : 1 ≤ q)
    (hx : Measurable (Y 1)) (stat : sourceDiagnostics P G S Y L q)
    (hi : (∫⁻ z, S z univ ^ q ∂P) ≠ ∞)
    (src : DS5.Mass.Bounds P G q c C R)
    (eq : ∀ᵐ z ∂P, 0 < p.w z → (S z).real univ = R z)
    (scale : ∀ᵐ z ∂P, (Δ z).toMeasure = restore h a p.x (Y 1 z).toMeasure) :
    Statistics p Δ q c (outputBound L (ENNReal.ofReal C)) := by
  obtain ⟨hu,hv⟩ := exit_read (Y:=Y) (p:=p) hh scale
  obtain ⟨fin,read⟩ := read_source hq ENNReal.ofReal_ne_top hx stat hi
    (source_cut hg hq hi src eq) hu hv
  rw [hg] at read
  refine ⟨?_,read.1,read.2.1,read.2.2.1,read.2.2.2⟩
  filter_upwards [fin,scale] with z hz hs _
  rw [fourth_eq,hs,restored_raw hh]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz)

#print axioms on_active
#print axioms source_cut
#print axioms fourth_eq
#print axioms exit_read
#print axioms snapshot_of_restore
#print axioms statistics_of_source
end DS5.Gate09
