import L10Row
import L10Raw

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open Group02.RegDensity ClockRoot
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
noncomputable section
namespace SHEUnified.TriHeat.JumpBand
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {M ε : ℝ}
    {S : ℝ≥0} {k : ℕ} {f g c : ScalarField Ω} {η K : ℝ} {ν : FiniteMeasure ℝ}
    {H : Input Ω} {J : ℝ≥0 → Ω → Conv.Space}

variable {Ξ : Type*} [MeasurableSpace Ξ] {mξ : Measure Ξ} [SFinite mξ]

/-- Finite-set test from TriHeatBochner, keeping the absolute integrability
needed when subtracting the damped pairing. -/
theorem source_integrable
    (Y : Ξ → Conv.Space) (q : Ξ → (ℝ × ℝ) → ℝ) (hy : Integrable Y mξ)
    (hq : Measurable (Function.uncurry q)) (hp : ∀ ξ z, 0 ≤ q ξ z)
    (he : ∀ᵐ ξ ∂mξ, q ξ =ᵐ[Clock.spaceTime S] ⇑(Y ξ)) :
    ∀ᵐ z ∂Clock.spaceTime S, Integrable (fun ξ => q ξ z) mξ := by
  let : SigmaFinite (Clock.spaceTime S) := by rw [ClockRoot.strip_eq]; infer_instance
  let H := fun z => ∫⁻ ξ, ENNReal.ofReal (q ξ z) ∂mξ
  have hm : Measurable H := hq.ennreal_ofReal.lintegral_prod_left
  let V := ∫ ξ, Y ξ ∂mξ
  have hset (B : Set (ℝ × ℝ)) (hb : MeasurableSet B) (hfin : Clock.spaceTime S B < ∞) :
      (∫⁻ z in B, H z ∂Clock.spaceTime S) =
        ENNReal.ofReal (∫ z in B, V z ∂Clock.spaceTime S) ∧
      0 ≤ ∫ z in B, V z ∂Clock.spaceTime S := by
    have hK : MeasurableSet (ClockRoot.strip S) := measurableSet_Ioo.prod MeasurableSet.univ
    let : IsFiniteMeasure ((Clock.spaceTime S).restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    rw [ClockRoot.strip_eq,Measure.restrict_apply hb] at hfin
    let x : Conv.Space := indicatorConstLp 2 (hb.inter hK) hfin.ne (1:ℝ)
    have test (y : Conv.Space) :
        ⟪x,y⟫ = ∫ z in B, (y z : ℝ) ∂Clock.spaceTime S := by
      rw [ClockRoot.strip_eq,Measure.restrict_restrict hb]
      exact L2.inner_indicatorConstLp_one _ _ _
    have hh : ∀ᵐ ξ ∂mξ, (∫⁻ z in B, ENNReal.ofReal (q ξ z) ∂Clock.spaceTime S) =
        ENNReal.ofReal ⟪x,Y ξ⟫ ∧ 0 ≤ ⟪x,Y ξ⟫ := by
      filter_upwards [he] with ξ hx
      have ha : q ξ =ᵐ[(Clock.spaceTime S).restrict B] ⇑(Y ξ) := ae_restrict_of_ae hx
      have hi : IntegrableOn (fun z => Y ξ z) B (Clock.spaceTime S) :=
        ((Lp.memLp _).mono_measure (Measure.restrict_le_self.trans
          (LinearInputs16.time_le S))).integrable (by norm_num)
      rw [test,integral_congr_ae ha.symm]
      exact ⟨(ofReal_integral_eq_lintegral_ofReal (hi.congr ha.symm)
        (ae_of_all _ (hp ξ))).symm,integral_nonneg (hp ξ)⟩
    have hn := hh.mono fun _ e => e.2
    unfold H V
    rw [← lintegral_lintegral_swap (μ:=mξ) (ν:=(Clock.spaceTime S).restrict B)
      (f:=fun ξ z => ENNReal.ofReal (q ξ z)) hq.ennreal_ofReal.aemeasurable,
      lintegral_congr_ae (hh.mono fun _ e => e.1),
      ← ofReal_integral_eq_lintegral_ofReal (hy.const_inner x) hn,← test,← integral_inner hy]
    exact ⟨rfl,integral_nonneg_of_ae hn⟩
  apply ae_of_forall_measure_lt_top_ae_restrict
  intro B hx hfin
  filter_upwards [ae_lt_top hm ((hset B hx hfin).1.trans_ne ENNReal.ofReal_ne_top)] with z hz
  have hqz : Measurable (fun ξ => q ξ z) := hq.comp (measurable_prodMk_right (y:=z))
  refine ⟨hqz.aestronglyMeasurable,?_⟩
  simpa only [HasFiniteIntegral,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (hp _ _),H] using hz

def massRow (r : Ξ → ℝ≥0 × ℝ) (a : Ξ → ℝ) (ξ : Ξ) (z : Plane) :=
  heatKernel (z.1-(r ξ).1) (z.2-(r ξ).2) * a ξ

theorem source_decay (Y : Ξ → Conv.Space) (r : Ξ → ℝ≥0 × ℝ) (a : Ξ → ℝ)
    (hy : Integrable Y mξ) (hr : Measurable r) (ha : Measurable a) (hp : ∀ ξ, 0 ≤ a ξ)
    (he : ∀ᵐ ξ ∂mξ, Y ξ = a ξ • Conv.atom S (r ξ).1 (r ξ).2)
    {L : ℝ} (hL : 0 ≤ L) :
    ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1,
      (∫ ξ, Y ξ ∂mξ : Conv.Space) z - L * ⟪probe hL hz,∫ ξ, Y ξ ∂mξ⟫ =
        ∫ ξ, decay L z ((r ξ).1,(r ξ).2) * massRow r a ξ z ∂mξ := by
  have hq : Measurable (Function.uncurry (massRow r a)) :=
    (heatMeas.comp
      ((measurable_snd.fst.sub (NNReal.continuous_coe.measurable.comp (hr.fst.comp measurable_fst))).prodMk
        (measurable_snd.snd.sub (hr.snd.comp measurable_fst)))).mul (ha.comp measurable_fst)
  have hn : ∀ ξ z, 0 ≤ massRow r a ξ z :=
    fun ξ z => mul_nonneg (heatKernel_nonneg _ _) (hp ξ)
  have hrep : ∀ᵐ ξ ∂mξ, massRow r a ξ =ᵐ[Clock.spaceTime S] ⇑(Y ξ) := by
    filter_upwards [he] with ξ hx
    rw [hx,ClockRoot.strip_eq]
    apply (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mpr
    filter_upwards [Restrict.atom_read S (r ξ).1 (r ξ).2 (a ξ)] with z hz
    intro hm
    exact (hz hm).symm
  filter_upwards [integral_rep Y _ hy hq hn hrep, source_integrable Y _ hy hq hn hrep,
    strip_time S] with z hz' hi ht
  intro hz
  rw [hz',← integral_inner hy,← integral_const_mul,
    ← integral_sub hi ((hy.const_inner _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [he] with ξ hx
  rw [hx,real_inner_smul_right,mul_left_comm L, pair_atom hL hz ht.2]
  unfold massRow
  ring

theorem source_nonneg (Y : Ξ → Conv.Space) (r : Ξ → ℝ≥0 × ℝ) (a : Ξ → ℝ)
    (hy : Integrable Y mξ) (hr : Measurable r) (ha : Measurable a) (hp : ∀ ξ, 0 ≤ a ξ)
    (he : ∀ᵐ ξ ∂mξ, Y ξ = a ξ • Conv.atom S (r ξ).1 (r ξ).2)
    {L : ℝ} (hL : 0 ≤ L) :
    ∀ᵐ z ∂Clock.spaceTime S, ∀ hz : 0 ≤ z.1,
      L * ⟪probe hL hz,∫ ξ, Y ξ ∂mξ⟫ ≤ (∫ ξ, Y ξ ∂mξ : Conv.Space) z := by
  filter_upwards [source_decay Y r a hy hr ha hp he hL] with z hx
  intro hz
  rw [← sub_nonneg,hx hz]
  exact integral_nonneg fun ξ => mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (heatKernel_nonneg _ _) (hp ξ))

end SHEUnified.TriHeat.JumpBand
end
