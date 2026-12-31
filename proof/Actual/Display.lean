import Actual.FieldPast
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

open SheTheorem Metric
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {Z : Ω → Space} {P : Measure Ω}

theorem read_limit (e : Space) (N : ℕ) : ∀ᵐ z ∂Clock.spaceTime N,
    Tendsto (fun m => simple m m m (realRead read e) z) atTop (𝓝 (realRead read e z)) := by
  let S := Limit.strip N
  have hm : MeasurableSet S := measurableSet_Ioc.prod MeasurableSet.univ
  have hi : IntegrableOn (realRead read e) S := by
    have h : Integrable (realRead read e) (Clock.spaceTime N) :=
      coords.integrable e _ (NNReal.coe_nonneg _)
    rw [on_strip] at h
    exact h
  let u := S.indicator (realRead read e)
  have hu : LocallyIntegrable u volume := (hi.integrable_indicator hm).locallyIntegrable
  rw [on_strip]
  filter_upwards [ae_restrict_of_ae (IsUnifLocDoublingMeasure.ae_tendsto_average volume hu 3),
    ae_restrict_mem hm] with z hz ht
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2
  rw [mul_zero] at he
  have hl := hz (fun m => origin m (home m z)) rad rad_lim (Eventually.of_forall (fun m => near m z))
  rw [show u z = _ from indicator_of_mem ht _] at hl
  apply hl.congr'
  obtain ⟨K,hK⟩ := exists_nat_gt |z.2|
  filter_upwards [he.eventually (gt_mem_nhds ht.1.1),eventually_ge_atTop N,eventually_ge_atTop K]
    with m hm' hN hK'
  have ht' : z.1 ≤ (m:ℝ) := by
    have hz' : z.1 ≤ (N:ℝ) := by simpa using ht.1.2
    exact hz'.trans (by exact_mod_cast hN)
  have hx : z.2 ∈ span m := by
    have := abs_lt.mp (hK.trans_le (show (K:ℝ) ≤ (m:ℝ) by exact_mod_cast hK'))
    exact ⟨by linarith,by linarith⟩
  have hc := home_fits ht' hx hm'
  rw [at_home,ite_eq_left hc,coeff,setAverage_eq,setAverage_eq]
  congr 1
  apply setIntegral_congr_fun measurableSet_closedBall
  intro w hw
  have hw' := earlier (fits hc).1 hw
  exact indicator_of_mem (show w ∈ S from ⟨⟨hw'.1.1,
    hw'.1.2.trans ((tile_iff m (home m z) z).mpr rfl).1.1.le |>.trans ht.1.2⟩,mem_univ _⟩) _

omit mΩ in
theorem display_eq (Z : Ω → Space) (ω : Ω) (n : ℕ) :
    value (slices (display Z) ω) =ᵐ[Clock.spaceTime n] value (read (Z ω)) := by
  have ht : ∀ᵐ z ∂Clock.spaceTime n, z.1 ∈ Ioc 0 ((n:ℝ≥0):ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht,read_limit (Z ω) n] with z hz he
  simp only [value,slices,display,Real.coe_toNNReal _ hz.1.le]
  rw [show (z.1,z.2) = z from rfl,he.limsup_eq]
  exact Real.coe_toNNReal _ (NNReal.coe_nonneg _)

theorem display_valid {hZ : Measurable Z} (h : pastFilter hZ ≤ F) (ω : Ω) :
    Valid (slices (display Z) ω) := by
  have hm : Measurable (fun z : Plane => display Z z.1.toNNReal ω z.2) :=
    (SHEClosed.Weighted.field_measurable F (display_pred h)).comp
      (f:=fun z => (ω,z)) (measurable_const.prodMk measurable_id)
  exact ⟨hm,fun n => (memLp_congr_ae (display_eq Z ω n)).mpr ((valid _).one n),
    fun n => (memLp_congr_ae (display_eq Z ω n)).mpr ((valid _).two n)⟩

theorem path_display {hZ : Measurable Z} (h : pastFilter hZ ≤ F) : path (display Z) = Z := by
  funext ω
  have hv := display_valid h ω
  have he : path (display Z) ω = ⟨embed hv,_,hv,rfl⟩ := by
    classical
    exact dite_eq_left hv
  rw [he]
  apply Subtype.ext
  funext n
  apply Prod.ext
  · exact Lp.ext (((hv.one n).coeFn_toLp.trans (display_eq Z ω n)).trans (first _ n).symm)
  · exact Lp.ext (((hv.two n).coeFn_toLp.trans (display_eq Z ω n)).trans (next _ n).symm)

theorem display_local {hZ : Measurable Z} (h : pastFilter hZ ≤ F) : LocalField P (display Z) :=
  represented_local coords (path_rep (ae_of_all _ (display_valid h))) (display_pred h)

end SHEClosed.Actual.PathSpace
