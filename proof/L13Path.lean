import L13Rows
import Unified.LinearInputs16.WalshLine
import Unified.LinearUnique16.Scalar
import Unified.Theory10.DriftBound

/- The finite-rank operator acts on the spatial input of W. No stochastic
   process, solution field or ordered coupling is assumed in this file. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.SpatialInput
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16 (Spatial Projects)
open OrderChain.Smooth (Frame)
set_option maxHeartbeats 1000000

variable (R : Frame)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {T : ℝ≥0} {f : ScalarField Ω} {G K : Input Ω}

def project (U : ℝ≥0 → Ω → ℝ → E) : ℝ≥0 → Ω → ℝ → E :=
  fun s ω => OrderChain.Rows.row R (U s ω)

variable {U : ℝ≥0 → Ω → ℝ → E}

lemma predictable (h : Tail.Pred F U) : Tail.Pred F (project R U) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact OrderChain.Rows.row_meas R (g:=fun p : ℝ≥0 × Ω => U p.1 p.2) h

lemma rows_ae (h : Tail.Pred F U) {ω : Ω} (hm : MemLp (slice U ω) 2 (Clock.spaceTime T)) :
    ∀ᵐ s : ℝ ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)), MemLp (U s.toNNReal ω) 2 volume := by
  have hp := slice_meas h ω
  have ha := hp.eNorm.pow_const (2:ℕ)
  have hf := ENNReal.pow_ne_top (n:=2) hm.eLpNorm_lt_top.ne
  rw [lp_sq hm.aestronglyMeasurable,Clock.spaceTime,lintegral_prod _ ha.aemeasurable] at hf
  filter_upwards [ae_lt_top ha.lintegral_prod_right' hf] with s hs
  have hr : Measurable (U s.toNNReal ω) := hp.comp (measurable_const.prodMk measurable_id)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hr.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat,slice] using hs

lemma vector_row (g : ℝ → Space) (hg : MemLp g 2 volume) :
    (∫⁻ y, ‖OrderChain.Rows.row R g y‖ₑ ^ 2) ≤ ∫⁻ y, ‖g y‖ₑ ^ 2 := by
  have split (u : ℝ → Space) (hu : MemLp u 2 volume) :
      (∫⁻ y, ‖u y‖ₑ ^ 2) = ∑' i, ∫⁻ y, ‖⟪Conv.basis i,u y⟫‖ₑ ^ 2 := by
    rw [← lintegral_tsum (fun i =>
      (((hu.const_inner (𝕜:=ℝ) (Conv.basis i)).aestronglyMeasurable.aemeasurable).eNorm.pow_const
        (2:ℕ)))]
    exact lintegral_congr fun y => Theory10.parseval_en Conv.basis (u y)
  rw [split _ (OrderChain.Rows.mem R g),split _ hg]
  apply ENNReal.tsum_le_tsum
  intro i
  simp_rw [OrderChain.Rows.row_inner R hg]
  exact OrderChain.Rows.contraction R (hg.const_inner (𝕜:=ℝ) (Conv.basis i))

lemma path_eq (h : Tail.Pred F U) (ω : Ω) (T : ℝ≥0) :
    (∫⁻ p, ‖slice U ω p‖ₑ ^ 2 ∂Clock.spaceTime T) =
      ∫⁻ s in Ioc (0:ℝ) (T:ℝ), ∫⁻ y, ‖U s.toNNReal ω y‖ₑ ^ 2 :=
  lintegral_prod _ ((slice_meas h ω).eNorm.pow_const (2:ℕ)).aemeasurable

lemma path (h : Tail.Pred F U) {ω : Ω} (hm : MemLp (slice U ω) 2 (Clock.spaceTime T))
    (contract : ∀ g : ℝ → E, MemLp g 2 volume →
      (∫⁻ y, ‖OrderChain.Rows.row R g y‖ₑ ^ 2) ≤ ∫⁻ y, ‖g y‖ₑ ^ 2) :
    (∫⁻ p, ‖slice (project R U) ω p‖ₑ ^ 2 ∂Clock.spaceTime T) ≤
      ∫⁻ p, ‖slice U ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
  refine (path_eq (predictable R h) ω T).le.trans (le_trans ?_ (path_eq h ω T).ge)
  apply lintegral_mono_ae
  filter_upwards [rows_ae h hm] with s hs
  exact contract (U s.toNNReal ω) hs

lemma mem_path (h : Tail.Pred F U) {ω : Ω} (hm : MemLp (slice U ω) 2 (Clock.spaceTime T))
    (contract : ∀ g : ℝ → E, MemLp g 2 volume →
      (∫⁻ y, ‖OrderChain.Rows.row R g y‖ₑ ^ 2) ≤ ∫⁻ y, ‖g y‖ₑ ^ 2) :
    MemLp (slice (project R U) ω) 2 (Clock.spaceTime T) := by
  have hf := ENNReal.pow_ne_top (n:=2) hm.eLpNorm_lt_top.ne
  rw [lp_sq hm.aestronglyMeasurable] at hf
  have hz := ne_top_of_le_ne_top hf (path R h hm contract)
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    (slice_meas (predictable R h) ω).aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using lt_top_iff_ne_top.mpr hz

theorem field (h : FieldL2 P F T f) : FieldL2 P F T (project R f) := by
  have hp : Tail.Pred F f := h.pred
  refine ⟨predictable R hp,?_⟩
  filter_upwards [h.mem] with ω hw
  exact mem_path R hp hw (fun _ => OrderChain.Rows.contraction R)

theorem input (h : InputL2 P F T G) : InputL2 P F T (project R G) := by
  refine ⟨predictable R h.pred,?_⟩
  filter_upwards [h.mem] with ω hw
  exact mem_path R h.pred hw (vector_row R)

theorem realizes (h : FieldL2 P F T f) : Projects P T R.Q f (project R f) := by
  filter_upwards [h.mem] with ω hw
  filter_upwards [rows_ae (show Tail.Pred F f from h.pred) hw] with s hs
  exact ⟨hs,OrderChain.Rows.mem R _,OrderChain.Rows.exact_projection R hs⟩

theorem coords (h : InputL2 P F T G) (x : Space) :
    ∀ᵐ ω ∂P, slice (coord x (project R G)) ω =ᵐ[Clock.spaceTime T]
      slice (project R (coord x G)) ω := by
  filter_upwards [h.mem] with ω hw
  have a : Tail.Pred F (coord x (project R G)) := ((input R h).coord_mem x).pred
  have b : Tail.Pred F (project R (coord x G)) := (field R (h.coord_mem x)).pred
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (slice_meas a ω) (slice_meas b ω))).mpr
  filter_upwards [rows_ae h.pred hw] with s hs
  exact ae_of_all _ fun y => OrderChain.Rows.row_inner R hs x y

lemma diff (h : InputL2 P F T G) (k : InputL2 P F T K) :
    ∀ᵐ ω ∂P, slice (project R (G-K)) ω =ᵐ[Clock.spaceTime T]
      slice (project R G - project R K) ω := by
  filter_upwards [h.mem,k.mem] with ω hw kw
  have a : Tail.Pred F (project R (G-K)) := predictable R (h.pred.sub k.pred)
  have b : Tail.Pred F (project R G - project R K) := (input R h).pred.sub (input R k).pred
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_eq_fun (slice_meas a ω) (slice_meas b ω))).mpr
  filter_upwards [rows_ae h.pred hw,rows_ae k.pred kw] with s hs ks
  exact ae_of_all _ fun y => congrFun (OrderChain.Rows.row_sub R hs ks) y

lemma stop (τ : Ω → WithTop ℝ≥0) (f : ScalarField Ω) :
    project R (stopField τ f) = stopField τ (project R f) := by
  funext s ω
  by_cases hs : 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω
  · have he : stopField τ f s ω = f s ω := by
      funext y
      exact ite_eq_left hs
    rw [project,he]
    funext y
    exact (ite_eq_left hs).symm
  · have he : stopField τ f s ω = 0 := by
      funext y
      exact ite_eq_right hs
    rw [project,he,OrderChain.Rows.zero]
    funext y
    exact (ite_eq_right hs).symm

end OrderChain.SpatialInput
#check OrderChain.SpatialInput.realizes
#print axioms OrderChain.SpatialInput.input
#print axioms OrderChain.SpatialInput.realizes
