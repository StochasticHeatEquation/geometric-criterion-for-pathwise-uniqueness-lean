import ShortNormV8
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Conditional (Scheme)
namespace Unified.Local16.ShortV8
open ClockRoot HeatStart Original05 Gaussian Stable
set_option maxHeartbeats 1400000
variable {Ω E : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ρ : Measure E} {N : Ω → E} {ξ : Ω → FiniteMeasure ℝ}
    {a γ q D x : ℝ} {δ r : ℝ≥0}

/- Local copy of the private moving-test limit in OriginalHeat05.
   A reader path has the required right limits for every input. -/
private theorem probe_limit {Y : Clock.Trajectory} {η : FiniteMeasure ℝ}
    {l : Filter ℝ≥0} {s : ℝ≥0} {R : ℝ} (hr : (s:ℝ) < R)
    (x : ℝ) (hl : l ≤ 𝓝 s) (hy : Tendsto Y l (𝓝 η)) :
    Tendsto (probe Y R x) l (𝓝 (evolve η (R-s) x)) := by
  obtain ⟨b,hsb,hb⟩ := exists_between hr
  obtain ⟨C,_,hc⟩ := MildKernel.bounds hb x
  have hs : (s:ℝ) ∈ Icc (0:ℝ) b := ⟨s.val_nonneg,hsb.le⟩
  let B := ‖-(1/2:ℝ)‖ * C
  have hvar (r : ℝ) (h : r ∈ Icc 0 b) (y : ℝ) :
      ‖MildKernel.φ R x r y - MildKernel.φ R x s y‖ ≤ B * ‖r - s‖ := by
    refine (convex_Icc (0:ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=fun t => MildKernel.φ R x t y)
      (f':=fun t => -(1/2:ℝ) * deriv (deriv (MildKernel.φ R x t)) y)
      (fun t (ht : t ∈ Icc (0:ℝ) b) => (MildKernel.time_deriv (ht.2.trans_lt hb) x y).hasDerivWithinAt)
      (fun t ht => ?_) hs h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (show ‖deriv (deriv (MildKernel.φ R x t)) y‖ ≤ C from
      (hc t ht y).2.2) (norm_nonneg _)
  have cont : Continuous (MildKernel.φ R x s) :=
    (continuous_heatKernel (sub_pos.mpr hr)).comp (continuous_const.sub continuous_id)
  have fixed := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C
    cont (fun y => (hc _ hs y).1) hy
  have ht := (NNReal.continuous_coe.tendsto s).mono_left hl
  have mass := ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp hy
  have upper := (((ht.sub_const (s:ℝ)).norm).const_mul B).mul mass
  rw [sub_self,norm_zero,mul_zero,zero_mul] at upper
  have err : Tendsto (fun r => probe Y R x r - pair (Y r) (MildKernel.φ R x s)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ upper
    filter_upwards [ht.eventually (gt_mem_nhds hsb)] with r hrt
    have hr' : (r:ℝ) ∈ Icc (0:ℝ) b := ⟨r.val_nonneg,le_of_lt hrt⟩
    unfold probe evolve pair MildKernel.φ
    rw [← integral_sub (slice_integrable (Y r) (sub_pos.mpr (hr'.2.trans_lt hb)) x)
      (slice_integrable (Y r) (sub_pos.mpr hr) x)]
    exact Clock.pairing_bound (hvar _ hr') _
  simpa only [probe,pair,sub_add_cancel,zero_add,MildKernel.φ,HeatStart.evolve] using! err.add fixed


theorem oscillation_meas (hm : Measurable ξ) {Y : Ω → Clock.Trajectory}
    (hy : ∀ t, Measurable (fun w => Y w t)) (hc : ∀ w, IsCadlag (Y w))
    (hD : (δ:ℝ) < D) (x : ℝ) :
    Measurable (fun w => oscillation δ D x (ξ w) (Y w)) := by
  let H (u : ℝ≥0) (w : Ω) := ‖probe (Y w) D x u - evolve (ξ w) D x‖ₑ
  have hx : Measurable (fun w => evolve (ξ w) D x) :=
    Absorption.joint_heat.comp (f:=fun w => (ξ w,D,x)) (hm.prodMk measurable_const)
  have hh (u : ℝ≥0) : Measurable (H u) :=
    ((Absorption.joint_heat.comp (f:=fun w => (Y w u,D-u,x))
      ((hy u).prodMk measurable_const)).sub hx).eNorm
  change Measurable (Tail.peak H δ)
  apply measurable_of_Ioi
  intro b
  have he : Tail.peak H δ ⁻¹' Ioi b = {w | b < H δ w} ∪
      ⋃ i : ℕ, ⋃ (_ : denseSeq ℝ≥0 i < δ), {w | b < H (denseSeq ℝ≥0 i) w} := by
    ext w
    simp only [Tail.peak,mem_preimage,mem_Ioi,lt_iSup_iff,mem_union,mem_ofPred_eq,mem_iUnion]
    constructor
    · rintro ⟨s,hs,hb⟩
      rcases hs.eq_or_lt with rfl | hs
      · exact Or.inl hb
      have hr : (s:ℝ) < D := (NNReal.coe_lt_coe.mpr hs).trans hD
      have hl := probe_limit hr x nhdsWithin_le_nhds ((hc w).isRightContinuous s).tendsto
      have hv : Tendsto (fun t => H t w) (𝓝[>] s) (𝓝 (H s w)) :=
        (hl.sub_const (evolve (ξ w) D x)).eNorm
      have hnear : ∀ᶠ t in 𝓝[>] s, t < δ ∧ b < H t w :=
        (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hs)).and
          (hv.eventually (lt_mem_nhds hb))
      obtain ⟨v,hv',hv''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
      obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hv')
      exact Or.inr ⟨i,(hv'' hi).1,(hv'' hi).2⟩
    · rintro (hb|⟨i,hi,hj⟩)
      · exact ⟨δ,le_rfl,hb⟩
      exact ⟨_,hi.le,hj⟩
  rw [he]
  exact (measurableSet_lt measurable_const (hh δ)).union
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      measurableSet_lt measurable_const (hh _))

abbrev FamilyPath (E : Type*) := FiniteMeasure ℝ × E → Clock.Trajectory

def reading (δ : ℝ≥0) (D x q : ℝ) (Y : FamilyPath E) (p : FiniteMeasure ℝ × E) :=
  normedPeak δ D x p.1 (Y p) ^ q

theorem reading_meas {Y : FamilyPath E} (hy : ∀ t, Measurable (fun p => Y p t))
    (hc : ∀ p, IsCadlag (Y p)) (hD : (δ:ℝ) < D) (x q : ℝ) :
    Measurable (reading δ D x q Y) := by
  have hm : Measurable (fun p : FiniteMeasure ℝ × E => evolve p.1 D x) :=
    Absorption.joint_heat.comp (f:=fun p : FiniteMeasure ℝ × E => (p.1,D,x)) (measurable_fst.prodMk measurable_const)
  exact ((oscillation_meas measurable_fst hy hc hD x).div
    (measurable_const.add hm.ennreal_ofReal)).pow_const q

/-- No restriction to events generated by the noise or by the starting state. -/
def FutureLaw (P : Measure Ω) (G : MeasurableSpace Ω) (N : Ω → E) (ρ : Measure E) : Prop :=
  ∀ A, MeasurableSet[G] A → ∀ B, MeasurableSet B → P (A ∩ N ⁻¹' B) = P A * ρ B

theorem event_product [IsProbabilityMeasure ρ] (hg : G ≤ m)
    (hx : Measurable[G] ξ) (hn : Measurable N) (hl : FutureLaw P G N ρ)
    {A : Set Ω} (ha : MeasurableSet[G] A) :
    ((P.restrict A).map ξ).prod ρ = (P.restrict A).map (fun w => (ξ w,N w)) := by
  have hx' := hx.mono hg le_rfl
  have hpair := hx'.prodMk hn
  apply Measure.prod_eq
  intro S B hs hb
  rw [Measure.map_apply hpair (hs.prod hb),Measure.map_apply hx' hs,
    Measure.restrict_apply (hpair (hs.prod hb)),Measure.restrict_apply (hx' hs),
    ← hl _ ((hx hs).inter ha) _ hb]
  apply congrArg P
  ext w
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem conditional_reader [IsProbabilityMeasure ρ] (hg : G ≤ m)
    (hx : Measurable[G] ξ) (hn : Measurable N) (hl : FutureLaw P G N ρ)
    {H : FiniteMeasure ℝ × E → ℝ≥0∞} (hh : Measurable H)
    {K : ℝ≥0∞} (hk : ∀ ν, (∫⁻ z, H (ν,z) ∂ρ) ≤ K)
    {U : Ω → ℝ≥0∞} (he : U =ᵐ[P] fun w => H (ξ w,N w)) :
    P⁻[U | G] ≤ᵐ[P] fun _ => K := by
  have hx' := hx.mono hg le_rfl
  apply ae_le_of_ae_le_trim
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := P.trim hg) (by fun_prop)
  intro A ha _
  rw [setLIntegral_condLExp_trim hg _ _ ha,setLIntegral_const,trim_measurableSet_eq hg ha,
    lintegral_congr_ae (ae_restrict_of_ae he)]
  change (∫⁻ w, H ((fun v => (ξ v,N v)) w) ∂P.restrict A) ≤ K * P A
  rw [← lintegral_map hh (hx'.prodMk hn),← event_product hg hx hn hl ha,
    lintegral_prod _ hh.aemeasurable]
  refine (lintegral_mono (g:=fun _ => K) hk).trans_eq ?_
  rw [lintegral_const,Measure.map_apply hx' MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]

variable {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {L : Driver P F a} {c : Scheme a} {Y : FamilyPath E}

theorem fixed_reader [F.IsComplete P] [F.IsRightContinuous] (h : SchemePath L c γ μ X u)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hD : 1+(δ:ℝ) ≤ D) (hd : D ≤ 128) (x : ℝ)
    (hj : a*γ < q) (hqa : q < a)
    (hh : Measurable (reading δ D x q Y)) (hn : MeasurePreserving N P ρ)
    (he : ∀ᵐ w ∂P, ∀ t, Y (μ,N w) t = X t w) :
    (∫⁻ z, reading δ D x q Y (μ,z) ∂ρ) ≤ bound a γ q δ := by
  have hm : Measurable (fun z => reading δ D x q Y (μ,z)) := hh.comp measurable_prodMk_left
  rw [← hn.map_eq,lintegral_map hm hn.measurable]
  refine le_trans ?_ (deterministic_moment h hδ hu hD hd x hj hqa)
  apply lintegral_mono_ae
  filter_upwards [he] with w hw
  change normedPeak δ D x μ (Y (μ,N w)) ^ q ≤ _
  simp only [show Y (μ,N w) = (fun t => X t w) from funext hw,le_refl]

def restarted (X : Paths.Process Ω) (r δ : ℝ≥0) (D x q : ℝ) (w : Ω) :=
  normedPeak δ D x (X r w) (fun t => X (r+t) w) ^ q

theorem conditional_short [IsProbabilityMeasure ρ] (had : RootAux.Admissible a γ)
    (hj : a*γ < q) (hx : Adapted F X) (hn : Measurable N) (hl : FutureLaw P (F r) N ρ)
    (hh : Measurable (reading δ D x q Y))
    (hk : ∀ ν, (∫⁻ z, reading δ D x q Y (ν,z) ∂ρ) ≤ bound a γ q δ)
    (he : ∀ᵐ w ∂P, ∀ t, X (r+t) w = Y (X r w,N w) t) :
    ∀ᵐ w ∂P, (P⁻[restarted X r δ D x q | F r] w)^(1/q) ≤
      constant a γ q * (δ:ℝ≥0∞)^((1-a*γ/2)/a) := by
  have hU : restarted X r δ D x q =ᵐ[P] fun w => reading δ D x q Y (X r w,N w) := by
    filter_upwards [he] with w hw
    change normedPeak δ D x (X r w) (fun t => X (r+t) w) ^ q =
      normedPeak δ D x (X r w) (Y (X r w,N w)) ^ q
    rw [funext hw]
  exact (conditional_reader (F.le r) (hx r) hn hl hh hk hU).mono
    (fun _ hw => root_bound had hj hw)

end Unified.Local16.ShortV8
