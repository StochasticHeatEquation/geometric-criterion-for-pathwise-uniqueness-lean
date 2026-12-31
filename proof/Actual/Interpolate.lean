import Actual.Dyadic
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace SHEClosed.Actual.Regularity
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {S : ℝ → Ω → ℝ}
    {K n : ℕ} {j : ℤ} {x z r q L H : ℝ}
variable {f : ℝ → ℝ}

def modification (f : ℝ → ℝ) (x : ℝ) := limsup (fun n => atLevel f n x) atTop

def regular (f : ℝ → ℝ) (r : ℝ) := ∀ K, ∀ᶠ n in atTop, uniformStep K n r f

theorem scale_limit (hr : 0 ≤ r) (hr' : r < 1) (hx : |x| < (K:ℝ))
    (h : ∀ m ≥ n, uniformStep K m r f) :
    Tendsto (fun m => atLevel f m x) atTop (𝓝 (modification f x)) ∧
    dist (atLevel f n x) (modification f x) ≤ r^(n+1)/(1-r) := by
  let y := fun m => atLevel f (m+n) x
  have he (m : ℕ) : dist (y m) (y (m+1)) ≤ r^(n+1) * r^m := by
    rw [← pow_add,show n+1+m = (m+n)+1 by omega]
    unfold y
    rw [show m+1+n = m+n+1 by omega]
    exact finer (h _ (by omega)) hx hr
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr' he)
  have ht : Tendsto (fun m => atLevel f m x) atTop (𝓝 z) := (tendsto_add_atTop_iff_nat n).mp hz
  rw [modification,ht.limsup_eq]
  exact ⟨ht,by simpa [y] using dist_le_of_le_geometric_of_tendsto₀ r _ hr' he hz⟩

theorem mod_limit (hr : 0 ≤ r) (hr' : r < 1) (hf : regular f r) (x : ℝ) :
    Tendsto (fun m => atLevel f m x) atTop (𝓝 (modification f x)) := by
  obtain ⟨K,hK⟩ := exists_nat_gt |x|
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hf K)
  exact (scale_limit hr hr' hK hn).1

theorem mod_cont (hr : 0 ≤ r) (hr' : r < 1) (hf : regular f r) :
    Continuous (modification f) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (|x|+1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf K)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  have he := (ht.comp (tendsto_add_atTop_nat 1)).div_const (1-r)
  have hb := (he.add ht).add he
  simp only [Function.comp_def,zero_div,zero_add] at hb
  obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop N).and (hb.eventually (gt_mem_nhds hε))).exists
  refine ⟨min 1 ((1/2:ℝ)^n),by positivity,fun z hz => ?_⟩
  have hx : |x| < (K:ℝ) := by linarith
  have hz' : |z| < (K:ℝ) := by
    have := (lt_min_iff.mp hz).1
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub z x]
  have hu := fun m (hm : n ≤ m) => hN m (hn.trans hm)
  have h1 := (scale_limit hr hr' hz' hu).2
  have h2 := (scale_limit hr hr' hx hu).2
  have h3 := across (hu n le_rfl) hz' hx (lt_min_iff.mp hz).2 hr
  rw [dist_comm] at h1
  exact (dist_triangle _ (atLevel f n x) _).trans_lt
    (lt_of_le_of_lt (add_le_add ((dist_triangle _ (atLevel f n z) _).trans
      (add_le_add h1 h3)) h2) h)

end SHEClosed.Actual.Regularity
