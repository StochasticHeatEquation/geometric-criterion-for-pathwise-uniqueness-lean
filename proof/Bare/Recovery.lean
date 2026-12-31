import Actual.Cutoffs
-- SHEClosed/Conditional/Recovery
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal CompactlySupported BoundedContinuousFunction
namespace SHEClosed.Conditional
variable {ι : Type*} [Countable ι] {F : ι → C_c(ℝ, ℝ)}
variable {Ω : Type*} [m : MeasurableSpace Ω]
theorem recover_adapted_ucp (P : Measure Ω) [IsFiniteMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (hd : DenseTests F) (v : Ω → ℝ≥0 → FiniteMeasure ℝ)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → ι → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω)) (hy : ∀ i, ∀ᵐ ω ∂P, IsCadlag (Y ω i))
    (hmv : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (v ω s.toNNReal).toMeasure.real univ = M ω s.toNNReal)
    (hyv : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, F i x ∂(v ω s.toNNReal)) = Y ω i s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ i t, Measurable[G t] (fun ω => Y ω i t))
    (c : ℕ → ι) (hc : ∀ n y, ‖F (c n) y‖ ≤ 1)
    (hone : ∀ y, Tendsto (fun n => F (c n) y) atTop (𝓝 1))
    (control : SHEClosed.Actual.UniformProb P (fun n ω => Y ω (c n)) M) :
    ∃ X : ℝ≥0 → Ω → FiniteMeasure ℝ, Adapted G X ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ᵐ ω ∂P, ExactPath F (M ω) (Y ω) (v ω) (fun t => X t ω) := by
  classical
  obtain ⟨k,hk,hu⟩ := cutoff_subsequence P (fun n ω => Y ω (c n)) M control
  have hex : ∀ᵐ ω ∂P, ∃ x, ExactPath F (M ω) (Y ω) (v ω) x := by
    filter_upwards [hm,ae_all_iff.mpr hy,hmv,ae_all_iff.mpr hyv,hu] with ω a b d e h
    exact exact_path hd _ _ _ a b d e (fun n => c (k n)) (fun n => hc _) (fun y => (hone y).comp hk) h
  let Z := fun ω => if h : ∃ x, ExactPath F (M ω) (Y ω) (v ω) x then h.choose else (fun _ => 0)
  have hz : ∀ᵐ ω ∂P, ExactPath F (M ω) (Y ω) (v ω) (Z ω) := by
    filter_upwards [hex] with ω h
    simpa only [Z, dite_eq_left h] using h.choose_spec
  refine ⟨fun t ω => Z ω t, ?_, ?_, hz⟩
  · intro t
    refine @measurable_of_dense_tests ι Ω _ (G t) F hd (fun ω => Z ω t) ?_ ?_
    · intro s hs
      apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (ham t hs)
      filter_upwards [hz] with ω hw
      simp only [mem_preimage, hw.mass]
    · intro i s hs
      apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hay i t hs)
      filter_upwards [hz] with ω hw
      simp only [mem_preimage, hw.tests]
  · intro ω
    change IsCadlag (Z ω)
    unfold Z
    split
    · next h => exact h.choose_spec.cadlag
    · exact IsCadlag.const
end SHEClosed.Conditional

-- Joint/Recovery
open MeasureTheory Filter Set Unified SHEClosed.Conditional
open scoped Topology NNReal CompactlySupported
namespace SHEClosed.Joint
variable {ι Ω : Type*} [Countable ι] {F : ι → C_c(ℝ, ℝ)} [m : MeasurableSpace Ω]

/-- The fixed-time continuous density clause is separate. No candidate
measure-valued process occurs among the inputs. -/
theorem recover_left_ucp (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (hd : DenseTests F) (v : Ω → ℝ≥0 → FiniteMeasure ℝ)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → ι → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω)) (hy : ∀ i, ∀ᵐ ω ∂P, IsCadlag (Y ω i))
    (hmv : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (v ω s.toNNReal).toMeasure.real univ = M ω s.toNNReal)
    (hyv : ∀ i, ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, F i x ∂(v ω s.toNNReal)) = Y ω i s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ i t, Measurable[G t] (fun ω => Y ω i t))
    (c : ℕ → ι) (hc : ∀ n y, ‖F (c n) y‖ ≤ 1)
    (hone : ∀ y, Tendsto (fun n => F (c n) y) atTop (𝓝 1))
    (control : SHEClosed.Actual.UniformProb P (fun n ω => Y ω (c n)) M)
    (μ : FiniteMeasure ℝ) (α : ℝ) (u : Paths.Field Ω)
    (hi : ∀ i, ∀ᵐ ω ∂P, Y ω i 0 = ∫ x, F i x ∂μ)
    (hg : α = 2 → ∀ᵐ ω ∂P, Continuous (M ω) ∧ ∀ i, Continuous (Y ω i))
    (hv : Measurable (fun p : Ω × ℝ => v p.1 p.2.toNNReal))
    (hdens : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (v p.1 p.2.toNNReal : Measure ℝ) = Paths.densityMeasure (u p.2.toNNReal p.1)) :
    ∃ X : Paths.Process Ω, Adapted G X ∧ (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ᵐ ω ∂P, ExactPath F (M ω) (Y ω) (v ω) (fun t => X t ω)) ∧
      Paths.RepresentsLeft P X u ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z u → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  obtain ⟨X,hx,hc,he⟩ := recover_adapted_ucp P G hd v M Y hm hy hmv hyv ham hay c hc hone control
  have ha : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω) := Eventually.of_forall hc
  have hl : Paths.RepresentsLeft P X u := by
    apply (left_iff_current (fun _ => hx.measurable) ha).mpr
    have hp := recovered_product P X v (fun _ => hx.measurable) hc hv (he.mono fun _ h => h.density)
    filter_upwards [hp,hdens] with p h h' using by rwa [h]
  refine ⟨X,hx,?_,hc,?_,he,hl,fun _ hz hl' => Paths.indistinguishable_of_left ha hz hl hl'⟩
  · filter_upwards [he, ae_all_iff.mpr hi] with ω h h'
    exact hd.separates _ _ fun i => (h.tests 0 i).trans (h' i)
  · intro hα
    filter_upwards [he,hg hα] with ω h h' using h.continuous h'.1 h'.2
end SHEClosed.Joint

-- Joint/Smooth
open MeasureTheory Filter Set Unified SHEClosed.Conditional
open scoped Topology NNReal CompactlySupported
namespace SHEClosed.Joint
variable {Ω : Type*} [m : MeasurableSpace Ω]

theorem recover_smooth_ucp (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (v : Ω → ℝ≥0 → FiniteMeasure ℝ)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → (C_c(ℝ,ℝ)) → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω))
    (hy : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, IsCadlag (Y ω f))
    (hmv : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (v ω s.toNNReal).toMeasure.real univ = M ω s.toNNReal)
    (hyv : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, f x ∂(v ω s.toNNReal)) = Y ω f s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ t, Measurable[G t] (fun ω => Y ω f t))
    (control : SHEClosed.Actual.UniformProb P (fun n ω => Y ω (cutoff n)) M)
    (μ : FiniteMeasure ℝ) (α : ℝ) (u : Paths.Field Ω)
    (hi : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Y ω f 0 = ∫ x, f x ∂μ)
    (hg : α = 2 → (∀ᵐ ω ∂P, Continuous (M ω)) ∧
      ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Continuous (Y ω f))
    (hv : Measurable (fun p : Ω × ℝ => v p.1 p.2.toNNReal))
    (hdens : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      (v p.1 p.2.toNNReal : Measure ℝ) = Paths.densityMeasure (u p.2.toNNReal p.1)) :
    ∃ X : Paths.Process Ω, Adapted G X ∧ (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = M ω t) ∧
      (∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        ∀ᵐ ω ∂P, ∀ t, (∫ x, f x ∂(X t ω)) = Y ω f t) ∧
      Paths.RepresentsLeft P X u ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z u → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  obtain ⟨d,hd,hsm⟩ := smooth_dense
  let F := Sum.elim d cutoff
  have hf : DenseTests F := by
    intro g ε he
    obtain ⟨i,h⟩ := hd g ε he
    exact ⟨Sum.inl i,h⟩
  have hs : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (F i) := Sum.rec hsm cutoff_spec.1
  obtain ⟨X,ha,h0,hc,hg',he,hl,hu⟩ := recover_left_ucp P G hf v M (fun ω i => Y ω (F i))
    hm (fun i => hy _ (hs i)) hmv (fun i => hyv _ (hs i)) ham (fun i => hay _ (hs i))
    Sum.inr (fun n y => (cutoff_spec.2.1 n y).2) cutoff_spec.2.2.1 control μ α u
    (fun i => hi _ (hs i)) (fun h => (hg h).1.and
      (ae_all_iff.mpr fun i => (hg h).2 _ (hs i))) hv hdens
  refine ⟨X,ha,h0,hc,hg',he.mono (fun _ h => h.mass),?_,hl,hu⟩
  intro f h
  filter_upwards [he,hy f h,hyv f h] with ω hw hcad hval
  have hcont := (hc ω).isRightContinuous.continuous_comp
    (FiniteMeasure.continuous_integral f.toBoundedContinuousFunction)
  intro t
  apply sub_eq_zero.mp
  refine right_closed_of_ae (f := fun r => (∫ x, f x ∂(X r ω)) - Y ω f r)
    (fun r => (hcont r).sub (hcad.isRightContinuous r)) (S := {0}) isClosed_singleton ?_ t
  filter_upwards [hw.density,hval] with s hd' hs'
  change (∫ x, f x ∂(X s.toNNReal ω)) - Y ω f s.toNNReal = 0
  rw [hd',hs',sub_self]
end SHEClosed.Joint

-- Weighted/Recovery
open MeasureTheory Set Filter Unified SHEClosed.Joint SHEClosed.Conditional
open scoped ENNReal NNReal Topology CompactlySupported
noncomputable section
namespace SHEClosed.Weighted
variable {Ω : Type*} [m : MeasurableSpace Ω]
theorem recover_from_tests_ucp (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (u : Paths.Field Ω)
    (hu : Paths.PredictableField G.predictable u)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → (C_c(ℝ,ℝ)) → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω))
    (hy : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, IsCadlag (Y ω f))
    (hyv : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      Integrable f (Paths.densityMeasure (u s.toNNReal ω)) ∧
        (∫ x, f x ∂(Paths.densityMeasure (u s.toNNReal ω))) = Y ω f s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ t, Measurable[G t] (fun ω => Y ω f t))
    (control : SHEClosed.Actual.UniformProb P (fun n ω => Y ω (cutoff n)) M)
    (μ : FiniteMeasure ℝ) (α : ℝ)
    (hi : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Y ω f 0 = ∫ x, f x ∂μ)
    (hg : α = 2 → (∀ᵐ ω ∂P, Continuous (M ω)) ∧
      ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Continuous (Y ω f))
    :
    ∃ X : Paths.Process Ω, Adapted G X ∧ (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = M ω t) ∧
      (∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        ∀ᵐ ω ∂P, ∀ t, (∫ x, f x ∂(X t ω)) = Y ω f t) ∧
      Paths.RepresentsLeft P X u ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z u → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  let v := fun ω t => finitePart (Paths.densityMeasure (u t ω))
  obtain ⟨k,hk,hs⟩ := cutoff_subsequence P (fun n ω => Y ω (cutoff n)) M control
  have hf : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      IsFiniteMeasure (Paths.densityMeasure (u s.toNNReal ω)) ∧
      (Paths.densityMeasure (u s.toNNReal ω)).real univ = M ω s.toNNReal := by
    filter_upwards [hs,ae_all_iff.mpr (fun n => hyv _ (cutoff_spec.1 n))] with ω h h'
    filter_upwards [ae_all_iff.mpr h'] with s hval
    apply finite_of_cutoffs _ k hk (fun n => (hval n).1)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h s.toNNReal ε he] with n hn
    rw [(hval (k n)).2]
    exact hn _ le_rfl
  refine recover_smooth_ucp P G v M Y hm hy ?_ ?_ ham hay control μ α u hi hg
    (measurable_finitePart.comp (measurable_density G u hu)) ?_
  · filter_upwards [hf] with ω h
    filter_upwards [h] with s hs
    exact (congrArg (fun ν : Measure ℝ => ν.real univ) (finitePart_eq hs.1)).trans hs.2
  · intro f h
    filter_upwards [hf,hyv f h] with ω a b
    filter_upwards [a,b] with s ha hb
    unfold v
    rw [finitePart_eq ha.1]
    exact hb.2
  · have hm := measurable_density G u hu
    have he : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
        IsFiniteMeasure (Paths.densityMeasure (u p.2.toNNReal p.1)) := by
      apply (Measure.ae_prod_iff_ae_ae _).mpr
      · exact hf.mono fun _ h => h.mono fun _ a => a.1
      · exact hm FiniteMeasure.measurableSet_isFiniteMeasure
    filter_upwards [he] with p h using finitePart_eq h
end SHEClosed.Weighted
end
