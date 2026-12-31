import Unified.Local16.Budget
import Unified.Local16.SignedFinite

/-! True martingale on the original filtration for bounded signed kernels
with a deterministic bound on integrated squared relative jumps. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Signed

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  {g : Ω × Point → ℝ} {M K : ℝ} {I : ℝ≥0 → Ω → ℝ}

theorem finite (D : MarkedPRM a P F) (h : SimpleWindow a F g) :
    Martingale (Laplace.density a g (D.value g)) F P ∧
    ∀ t, ∀ E : Set Ω, MeasurableSet[F 0] E →
      (∫ ω in E, Laplace.density a g (D.value g) t ω ∂P) = P.real E := by
  obtain ⟨A,hA⟩ := h.support
  obtain ⟨B,hB⟩ := h.bounded
  let d : Data a F := ⟨g,A,B,h.pred,hB,hA⟩
  exact ⟨d.martingale D, fun t _ hE => d.initial D t hE⟩

theorem ui (D : MarkedPRM a P F) (h : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ M)
    {t : ℝ≥0} (hc : ∀ᵐ ω ∂P, Budget a g t ω K) :
    UniformIntegrable (fun n => Laplace.density a (restrictKernel a M g n)
      (D.value (restrictKernel a M g n)) t) 1 P := by
  let u := restrictKernel a M g
  have hu := (approx a M h).finite
  let v := fun n z => 2 * u n z
  have hv (n) : SimpleWindow a F (v n) := twice_window (hu n)
  refine ui_of_square (v := fun n => Laplace.density a (v n) (D.value (v n)) t)
    (Real.exp_pos K) (fun n => (density_meas D (hu n) t).mono (F.le t) le_rfl)
    (fun n => (finite D (hv n)).1.integrable t) (fun _ _ => (Real.exp_pos _).le) ?_ ?_
  · intro n
    simpa using (finite D (hv n)).2 t univ MeasurableSet.univ
  · exact fun n => hc.mono fun _ hw => (hw.restrict h hb n).square D

variable {D : MarkedPRM a P F}

theorem limit (hi : Compensated D g I) (hb : ∀ z, |g z| ≤ M) {t : ℝ≥0}
    (hc : ∀ᵐ ω ∂P, Budget a g t ω K) :
    Integrable (Laplace.density a g I t) P ∧
    TendstoInMeasure P (fun n => Laplace.density a (restrictKernel a M g n)
      (D.value (restrictKernel a M g n)) t) atTop (Laplace.density a g I t) ∧ ∀ B : Set Ω,
      Tendsto (fun n => ∫ ω in B, Laplace.density a (restrictKernel a M g n)
        (D.value (restrictKernel a M g n)) t ω ∂P) atTop
          (𝓝 (∫ ω in B, Laplace.density a g I t ω ∂P)) := by
  let u := restrictKernel a M g
  have hu : Approx a F g u := approx a M hi.predictable
  have hui := ui D hi.predictable hb hc
  have hlim : TendstoInMeasure P (fun n => D.value (u n) t) atTop (I t) := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((D.approx_iff hi.localCost hi.predictable hu I).mpr hi.isIntegral t (ε/2) (half_pos hε))
      (fun _ => bot_le) ?_
    intro n
    apply measure_mono
    intro ω hw
    exact ⟨t,le_rfl,(half_lt_self hε).trans_le (by simpa [Real.dist_eq] using hw)⟩
  let f (n : ℕ) := Laplace.density a (u n) (D.value (u n)) t
  have hfi (n) : Integrable (f n) P := (finite D (hu.finite n)).1.integrable t
  have hm (n) := (hfi n).aestronglyMeasurable
  have he : TendstoInMeasure P f atTop (Laplace.density a g I t) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
    intro ns hs
    obtain ⟨ms,hm',hw⟩ := (hlim.comp hs.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms,hm',?_⟩
    filter_upwards [hw,hc] with ω hω hω'
    have ha := hω'.converges hi.predictable hb
    exact (hω.neg.sub (ha.comp (hs.tendsto_atTop.comp hm'.tendsto_atTop))).rexp
  have hj := hui.integrable_of_tendstoInMeasure he
  exact ⟨hj,he,tendsto_setIntegral_of_L1' _ (Eventually.of_forall hfi)
    (tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hm
      (memLp_one_iff_integrable.mpr hj) hui.unifIntegrable he)⟩

theorem martingale (hi : Compensated D g I) (hb : ∀ z, |g z| ≤ M)
    (hc : ∀ t, ∃ K, ∀ᵐ ω ∂P, Budget a g t ω K) :
    Martingale (Laplace.density a g I) F P := by
  have hint (t) : Integrable (Laplace.density a g I t) P := by
    obtain ⟨K,h⟩ := hc t
    exact (limit hi hb h).1
  refine ⟨fun t => (hi.laplace_adapted t).stronglyMeasurable,?_⟩
  intro s t hst
  obtain ⟨Ks,hs⟩ := hc s
  obtain ⟨Kt,ht⟩ := hc t
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hint t)
    (fun _ _ _ => (hint s).integrableOn) ?_ (hi.laplace_adapted s).aestronglyMeasurable).symm
  intro E hE _
  exact tendsto_nhds_unique_of_eventuallyEq ((limit hi hb hs).2.2 E)
    ((limit hi hb ht).2.2 E) (Eventually.of_forall fun n =>
      (finite D ((approx a M hi.predictable).finite n)).1.setIntegral_eq hst hE)

theorem initial (hi : Compensated D g I) (hb : ∀ z, |g z| ≤ M) {t : ℝ≥0}
    (hc : ∀ᵐ ω ∂P, Budget a g t ω K) {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    (∫ ω in E, Laplace.density a g I t ω ∂P) = P.real E :=
  tendsto_nhds_unique_of_eventuallyEq ((limit hi hb hc).2.2 E) tendsto_const_nhds
    (Eventually.of_forall fun n => (finite D ((approx a M hi.predictable).finite n)).2 t E hE)

end Unified.Local16.Signed
