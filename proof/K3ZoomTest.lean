import K3Physical
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem CriticalGeometry
open scoped NNReal ENNReal
namespace SHEUnified.K3.Zoom

def read (k d : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :=
  (1-d)^(-k-1/2) * ψ (x/Real.sqrt (1-d))

theorem read_zoom (ν : FiniteMeasure ℝ) {d : ℝ} (hd : d < 1) (k : ℝ)
    {ψ : ℝ → ℝ} (hc : Continuous ψ) :
    (∫ x, ψ x ∂(zoomState ν (1-d) k 0 : Measure ℝ)) =
      ∫ x, read k d ψ x ∂(ν : Measure ℝ) := by
  have h := sub_pos.mpr hd
  change (∫ x, ψ x ∂zoomLaw ν (1-d) k 0) = _
  rw [zoomLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (by fun_prop) hc.aestronglyMeasurable]
  simp only [sub_zero,read,integral_const_mul]

theorem uniform_read (k : ℝ) {ψ : ℝ → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ d in 𝓝[>] (0:ℝ), d < 1 ∧
        (∀ x, x ∉ Icc (-R) R → ψ x = 0 ∧ read k d ψ x = 0) ∧
        (∀ x, |read k d ψ x| ≤ C ∧ |read k d ψ x - ψ x| ≤ ε) := by
  obtain ⟨R,hR,h⟩ := hs.isBounded.subset_closedBall_lt 0 0
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  refine ⟨R,|M|+1,hR,by positivity,?_⟩
  intro ε he
  let U := Icc (0:ℝ) (1/2) ×ˢ Icc (-R) R
  let G := fun p : ℝ × ℝ => read k p.1 ψ p.2
  have cg : ContinuousOn G U := by
    intro p hp
    have h1 : 0 < 1 - p.1 := by linarith [hp.1.2]
    apply ContinuousAt.continuousWithinAt
    unfold G read
    fun_prop (disch := positivity)
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cg)
    (min ε 1) (lt_min he one_pos)
  have ez (x) (hx : x ∉ Icc (-R) R) : ψ x = 0 := by
    by_contra hn
    have hz := Metric.mem_closedBall.mp (h (subset_tsupport _ hn))
    rw [dist_zero_right,Real.norm_eq_abs] at hz
    exact hx (abs_le.mp hz)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (lt_min (by norm_num : (0:ℝ) < 1/2) hη))] with d hd hd'
  have hp : 0 < d := hd
  have hi : d < 1 := by linarith [(lt_min_iff.mp hd').1]
  have out (x) (hx : x ∉ Icc (-R) R) : ψ x = 0 ∧ read k d ψ x = 0 := by
    refine ⟨ez x hx,?_⟩
    have ht : 0 < Real.sqrt (1-d) := Real.sqrt_pos.mpr (sub_pos.mpr hi)
    have ht' : Real.sqrt (1-d) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (show 1-d ≤ 1 by linarith)
    have hz : x/Real.sqrt (1-d) ∉ Icc (-R) R := by
      intro hm
      have ha := (div_le_iff₀ ht).mp hm.2
      have hb := (le_div_iff₀ ht).mp hm.1
      exact hx ⟨by nlinarith,by nlinarith⟩
    rw [read,ez _ hz,mul_zero]
  refine ⟨hi,out,?_⟩
  intro x
  by_cases hx : x ∈ Icc (-R) R
  · have a : (d,x) ∈ U := ⟨⟨hp.le,(lt_min_iff.mp hd').1.le⟩,hx⟩
    have b : ((0:ℝ),x) ∈ U := ⟨⟨le_rfl,by norm_num⟩,hx⟩
    have t := hh _ a _ b (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hp,hp.le] using
      (lt_min_iff.mp hd').2)
    have e : |read k d ψ x - ψ x| < min ε 1 := by
      simpa [G,Real.dist_eq,read] using t
    simp only [Real.norm_eq_abs] at hM
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (read k d ψ x) (ψ x),
      (lt_min_iff.mp e).2,hM x,le_abs_self M],(lt_min_iff.mp e).1.le⟩
  rw [(out _ hx).1,(out _ hx).2,sub_zero,abs_zero]
  exact ⟨by positivity,he.le⟩
#print axioms uniform_read
#print axioms read_zoom
end SHEUnified.K3.Zoom