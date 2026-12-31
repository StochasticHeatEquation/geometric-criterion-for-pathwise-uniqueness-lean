import L13Drift

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}


open OrderChain.Spatial (heat_contract heat_meas)
variable {f : ℝ → H}

def SourceRep (P : Measure Ω) (T : ℝ≥0) (g : Ω → ℝ → H) (w : ScalarField Ω) :=
  ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(g ω r) =ᵐ[volume] w r.toNNReal ω

theorem SourceRep.stopped (h : SourceRep P T g w) (σ : Ω → ℝ≥0) :
    SourceRep P T (capped σ g) (stopField (liftTime σ) w) := by
  filter_upwards [h] with ω hw
  filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with r hr hi
  by_cases hh : r ≤ (σ ω:ℝ)
  · simp only [capped,indicator_of_mem (show r ∈ Ioc (0:ℝ) (σ ω:ℝ) from ⟨hi.1,hh⟩)]
    filter_upwards [hr] with y hy
    simp only [hy,stopField,liftTime,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,hh,
      Real.toNNReal_pos,hi.1,and_self,if_true]
  rw [capped,indicator_of_notMem (show r ∉ Ioc (0:ℝ) (σ ω:ℝ) from fun h' => hh h'.2)]
  filter_upwards [Lp.coeFn_zero ℝ 2 volume] with y hy
  simp only [hy,stopField,liftTime,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe,hh,
    and_false,if_false,Pi.zero_apply]

lemma transfer_meas {x y : Ω → H} (hx : Measurable[F t] x) (he : x =ᵐ[P] y) :
    Measurable[F t] y := by
  intro A hA
  have hm := hx hA
  have hn (B : Set Ω) (hb : ∀ ω ∈ B, x ω ≠ y ω) : MeasurableSet[F t] B := by
    apply Filtration.IsComplete.measurableSet_of_null (μ:=P)
    exact measure_mono_null (show B ⊆ {ω | ¬ x ω = y ω} from fun ω h => hb ω h)
      (ae_iff.mp he)
  have h₁ := hn ((x ⁻¹' A) \ (y ⁻¹' A)) fun ω h e => h.2 (show y ω ∈ A from e ▸ h.1)
  have h₂ := hn ((y ⁻¹' A) \ (x ⁻¹' A)) fun ω h e => h.2 (show x ω ∈ A from e.symm ▸ h.1)
  have eq : y ⁻¹' A = ((x ⁻¹' A) \ ((x ⁻¹' A) \ (y ⁻¹' A))) ∪ ((y ⁻¹' A) \ (x ⁻¹' A)) := by
    ext ω
    simp only [mem_union,Set.mem_sdiff]
    tauto
  rw [eq]
  exact (hm.diff h₁).union h₂

open Classical in
def asRow (v : ℝ → ℝ) : H :=
  if h : MemLp v 2 volume then h.toLp v else 0

lemma asRow_eq {a : ℝ → ℝ} {x : H} (hx : ⇑x =ᵐ[volume] a) : asRow a = x := by
  have hh := (Lp.memLp x).ae_eq hx
  rw [asRow,dite_eq_left hh]
  exact Lp.ext (hh.coeFn_toLp.trans hx.symm)

lemma asRow_meas {A : Type*} [MeasurableSpace A] {v : A → ℝ → ℝ}
    (hv : Measurable (Function.uncurry v)) : Measurable (fun a => asRow (v a)) := by
  classical
  let U := {a | MemLp (v a) 2 volume}
  have hu : MeasurableSet U := by
    have h : U = {a | ∫⁻ y, ‖v a y ^ 2‖ₑ < ∞} := by
      ext a
      have hm : Measurable (v a) := hv.comp (measurable_const.prodMk measurable_id)
      simp only [U,mem_setOf_eq,memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
      exact ⟨fun h => hasFiniteIntegral_iff_eNorm.mp h.2, fun hh =>
        ⟨(hm.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr hh⟩⟩
    rw [h]
    exact measurableSet_lt ((hv.pow_const 2).enorm.lintegral_prod_right') measurable_const
  let w := fun a y => if a ∈ U then v a y else 0
  have hw : Measurable (Function.uncurry w) :=
    Measurable.ite (hu.preimage measurable_fst) hv measurable_const
  apply OrderChain.Spatial.from_rows hw
  intro a
  by_cases h : a ∈ U
  · have hm : MemLp (v a) 2 volume := h
    rw [asRow,dite_eq_left hm]
    filter_upwards [hm.coeFn_toLp] with y hy
    simp only [w,ite_eq_left h,hy]
  rw [asRow,dite_eq_right (show ¬MemLp (v a) 2 volume from h)]
  filter_upwards [Lp.coeFn_zero ℝ 2 volume] with y hy
  simp only [w,ite_eq_right h,hy,Pi.zero_apply]

theorem drift_meas (hD : ValidDomain D) (hw : PredictableField F w)
    (he : SourceRep P T g w) (hs : s ≤ t) (ht : t ≤ T) :
    Measurable[F t] (fun ω => drift hD s t (g ω)) := by
  let z := fun ω r => asRow (w (min (Real.toNNReal r) t) ω)
  have hm : Measurable[F t] (fun ω => drift hD s t (z ω)) := by
    have hp := AnyRank.Delayed.past hw (t:ℝ)
    rw [Real.toNNReal_coe] at hp
    letI : MeasurableSpace Ω := F t
    have hz : Measurable (Function.uncurry z) :=
      asRow_meas (v:=fun p : Ω × ℝ => w (min p.2.toNNReal t) p.1)
        (hp.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))
    simp_rw [drift_eq]
    exact ((heat_meas (domProof D hD) t (measurable_real_toNNReal.comp measurable_snd)
      hz).stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ)))).measurable
  apply transfer_meas hm (P:=P)
  filter_upwards [he] with ω h
  rw [drift_eq,drift_eq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp h),
      ae_restrict_mem measurableSet_Ioc] with r hr hu
  have hr₀ := hr ⟨lt_of_le_of_lt s.coe_nonneg hu.1,hu.2.trans (NNReal.coe_le_coe.mpr ht)⟩
  dsimp only [z]
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2),asRow_eq hr₀]

end AnyRank.Caps
#print axioms AnyRank.Caps.drift_meas
