import RigidClosure.ZeroProbe

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s b S θ : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law} {f : ℝ → ℝ}


open Theory06.Vague (Chart Part embed embed_dense state_represents code code_vague)

/-- Compactness of each weighted chart converts common finite-test
control into a modulus for the actual embedding of finite states. -/
theorem Spectral.chart_modulus (e : Spectral K k ρ Φ) (tests : nearTests Φ) (L : ℝ) :
    Theory06.Vague.modulus (embed L) (fun _ : ℕ => fun x => Φ x.val) := by
  intro ε he
  obtain ⟨m,g,δ,hd,hu⟩ := e.all_tests tests (show 0 < max 1 L by positivity) he
  by_contra bad
  have ex (n : ℕ) : ∃ a b : Part L, dist (embed L a) (embed L b) < 1/(n+1:ℝ) ∧
      ε ≤ |Φ a.val - Φ b.val| := by
    by_contra no
    refine bad ⟨1/(n+1:ℝ),by positivity,?_⟩
    intro a b h _
    rw [Real.dist_eq]
    exact lt_of_not_ge fun h' => no ⟨a,b,h,h'⟩
  choose a b close far using ex
  obtain ⟨z,j,hj,lim⟩ := CompactSpace.tendsto_subseq (fun n => embed L (a n))
  obtain ⟨μ,fin,_,hμ⟩ := state_represents L z
  letI := fin
  have d0 : Tendsto (fun n => dist (embed L (a n)) (embed L (b n))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => (close n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have lim' : Tendsto (fun n => embed L (b (j n))) atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    filter_upwards [(d0.comp hj.tendsto_atTop).eventually (gt_mem_nhds (half_pos hη)),
      Metric.tendsto_nhds.mp lim _ (half_pos hη)] with n h₁ h₂
    exact (dist_triangle_left _ _ _).trans_lt
      ((add_lt_add h₁ h₂).trans_eq (add_halves η))
  have seq (x : ℕ → Part L) (hit : Tendsto (fun n => embed L (x (j n))) atTop (𝓝 z)) :
      realVague (fun n => ((x (j n)).val : Measure ℝ)) μ := by
    apply (code_vague (fun n => inferInstance)).mp
    rw [hμ]
    exact (continuous_subtypeVal.tendsto z).comp hit
  have ev : ∀ᶠ n in atTop, ∀ i,
      |reads (g i) (a (j n)).val - reads (g i) (b (j n)).val| < δ := by
    refine eventually_all.mpr fun i => ?_
    have v := ((seq a lim (g i)).sub (seq b lim' (g i))).abs
    exact v.eventually (gt_mem_nhds (by simpa using hd))
  obtain ⟨n,hn⟩ := ev.exists
  have h (x : Part L) : moment x.val 128 ≤ max 1 L :=
    (show moment x.val 128 ≤ L from x.property).trans (le_max_right _ _)
  exact (far (j n)).not_gt (hu _ _ (h _) (h _) hn)

theorem Spectral.charts (e : Spectral K k ρ Φ) (tests : nearTests Φ) : chartData Φ := by
  intro L
  obtain ⟨g,hg,hc⟩ := Theory06.Vague.extend_dense (embed_dense L) (e.chart_modulus tests L)
  exact ⟨g 0,hc.continuous 0,hg 0⟩

/-- A single time of smoothing suffices, with the exponent used by
the same combined bound. No period-average regularity is assumed. -/
theorem Spectral.extension_of_smoothing (e : Spectral K k ρ Φ) (hb : b ∈ Ioc (0:ℝ) 1)
    (sm : testSmoothing (transition K k b) θ) (hs : 0 ≤ S) (h : spectralHolder Φ S θ) :
    ∃ a : chartData Φ, Extends Φ (chartValue a) := by
  let a := e.charts (e.test_control hb sm hs h)
  exact ⟨a,chartValue_extends e a⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.Spectral.chart_modulus
#print axioms Unified.JointTransport.Rigidity.Spectral.chart_modulus
#check @Unified.JointTransport.Rigidity.Spectral.charts
#print axioms Unified.JointTransport.Rigidity.Spectral.charts
#check @Unified.JointTransport.Rigidity.Spectral.extension_of_smoothing
#print axioms Unified.JointTransport.Rigidity.Spectral.extension_of_smoothing
