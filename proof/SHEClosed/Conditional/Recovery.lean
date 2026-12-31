module

public import SHEClosed.Conditional.MeasurablePaths
public import SHEClosed.Conditional.Jumps
public import SHEClosed.Conditional.CutoffSubsequence
public import Mathlib.Probability.Process.Adapted

/-! Construct a single adapted weak path, including its left limits, from
scalar coordinates. Time-slice measures need only be prescribed a.e. -/
@[expose] public section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal CompactlySupported BoundedContinuousFunction
namespace SHEClosed.Conditional
variable {ι : Type*} [Countable ι] {F : ι → C_c(ℝ, ℝ)}

structure ExactPath (F : ι → C_c(ℝ, ℝ)) (M : ℝ≥0 → ℝ) (Y : ι → ℝ≥0 → ℝ)
    (v X : ℝ≥0 → FiniteMeasure ℝ) : Prop where
  tests : ∀ t i, (∫ x, F i x ∂(X t)) = Y i t
  mass : ∀ t, (X t).toMeasure.real univ = M t
  left : ∀ t : ℝ≥0, 0 < t →
    (X.leftLim t).toMeasure.real univ = M.leftLim t
  density : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), X s.toNNReal = v s.toNNReal
  cadlag : IsCadlag X
  continuous : Continuous M → (∀ i, Continuous (Y i)) → Continuous X

theorem exact_path (hd : DenseTests F) (v : ℝ≥0 → FiniteMeasure ℝ)
    (M : ℝ≥0 → ℝ) (Y : ι → ℝ≥0 → ℝ) (hm : IsCadlag M) (hy : ∀ i, IsCadlag (Y i))
    (hmv : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (v s.toNNReal).toMeasure.real univ = M s.toNNReal)
    (hyv : ∀ i, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x, F i x ∂(v s.toNNReal)) = Y i s.toNNReal)
    (c : ℕ → ι) (hc : ∀ n y, ‖F (c n) y‖ ≤ 1)
    (hone : ∀ y, Tendsto (fun n => F (c n) y) atTop (𝓝 1))
    (hu : ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ T, dist (Y (c n) t) (M t) < ε) :
    ∃ X, ExactPath F M Y v X := by
  classical
  obtain ⟨X,hr,hv,hl⟩ := represent_paths hd v M Y hm hy hmv hyv
  let L := fun t => if h : 0 < t then (hl t h).exists.choose else (0 : FiniteMeasure ℝ)
  have hL (t) (ht : 0 < t) : Represents F (Function.leftLim M t)
      (fun i => Function.leftLim (Y i) t) (L t) := by
    simp only [L, dite_eq_left ht]
    exact (hl t ht).exists.choose_spec
  have hmass := recovered_mass_of_cutoffs (fun n => (F (c n)).toBoundedContinuousFunction)
    hc hone X L (fun n => Y (c n)) M (fun n => hy _) hm
    (fun n t => ((hr t).2 _).symm) (fun n t ht => ((hL t ht).2 _).symm) hu
  have hw := weak_paths hd X M Y hm hy hr hmass.1 (fun t ht => ⟨L t,hL t ht,hmass.2 t ht⟩)
  refine ⟨X,fun t => (hr t).2,hmass.1,?_,hv,hw,
    fun hmc hyc => weak_continuous hd X M Y hmc hyc hr hmass.1⟩
  intro t ht
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  have hlim : Tendsto X (𝓝[<] t) (𝓝 (L t)) := by
    apply hd.tendsto_weak
    · simp_rw [hmass.1, hmass.2 t ht]
      exact hm.tendsto_nhdsLT_leftLim _
    · intro i
      simp_rw [fun r => (hr r).2 i, (hL t ht).2 i]
      exact (hy i).tendsto_nhdsLT_leftLim _
  rw [tendsto_nhds_unique (hw.tendsto_nhdsLT_leftLim t) hlim]
  exact hmass.2 t ht

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- Deterministic remainder, disappearing tail clock and stopped noise estimate. -/
def CutoffControl (P : Measure Ω) (W : ℕ → Ω → ℝ≥0 → ℝ) (M : Ω → ℝ≥0 → ℝ) : Prop :=
  ∀ T : ℝ≥0, ∃ (D A : ℕ → Ω → ℝ) (N : ℕ → Ω → ℝ≥0 → ℝ) (C : ℝ),
    (∀ n, AEStronglyMeasurable (D n) P) ∧ (∀ n, AEStronglyMeasurable (A n) P) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 0)) ∧
    (∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, dist (W n ω t) (M ω t) ≤ D n ω + |N n ω t|) ∧
    ∀ (n : ℕ) (δ η : ℝ), 0 < δ → 0 < η →
      P {ω | ∃ t ≤ T, δ < |N n ω t|} ≤ P {ω | η ≤ A n ω} + ENNReal.ofReal (C * η / δ)

theorem recover_adapted (P : Measure Ω) [IsFiniteMeasure P] (G : Filtration ℝ≥0 m)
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
    (control : CutoffControl P (fun n ω => Y ω (c n)) M) :
    ∃ X : ℝ≥0 → Ω → FiniteMeasure ℝ, Adapted G X ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      ∀ᵐ ω ∂P, ExactPath F (M ω) (Y ω) (v ω) (fun t => X t ω) := by
  classical
  obtain ⟨k,hk,hu⟩ := cutoff_subsequence P (fun n ω => Y ω (c n)) M (by
    intro T
    obtain ⟨D,A,N,C,d,a,hd',ha,he,ht⟩ := control T
    exact cutoff_in_probability P _ M T D A N C d a hd' ha he ht)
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

theorem recovered_product (P : Measure Ω) [SFinite P]
    (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (v : Ω → ℝ≥0 → FiniteMeasure ℝ)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ ω, IsCadlag (fun t => X t ω))
    (hv : Measurable (fun p : Ω × ℝ => v p.1 p.2.toNNReal))
    (he : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), X s.toNNReal ω = v ω s.toNNReal) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))), X p.2.toNNReal p.1 = v p.1 p.2.toNNReal := by
  obtain ⟨f,sep⟩ := separating_tests
  let L := fun n (μ : FiniteMeasure ℝ) => ∫ y, f n y ∂μ
  have h (n : ℕ) : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
      L n (X p.2.toNNReal p.1) = L n (v p.1 p.2.toNNReal) := by
    have hr := right_joint (g := fun t ω => L n (X t ω))
      (fun t => (pairing_measurable (f n)).comp (hm t))
      (fun ω => (hc ω).isRightContinuous.continuous_comp (FiniteMeasure.continuous_integral (f n)))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hr ((pairing_measurable (f n)).comp hv))).mpr
    filter_upwards [he] with ω hw
    filter_upwards [hw] with t ht using congrArg (L n) ht
  filter_upwards [ae_all_iff.mpr h] with p hp using sep _ _ hp
