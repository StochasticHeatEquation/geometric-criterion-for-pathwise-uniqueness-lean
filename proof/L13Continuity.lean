import L13Semigroup
import L13Common

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Analytic
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open OrderChain.Rank (H)
set_option maxHeartbeats 730000
variable {D : Domain} {a b r s t : ℝ≥0}

lemma diagonal_mask (hD : ValidDomain D) (x : H) {s t : ℕ → ℝ≥0}
    (h : ∀ n, s n < t n) (hs : Tendsto s atTop (𝓝 r)) (ht : Tendsto t atTop (𝓝 r)) :
    Tendsto (fun n => op hD (s n) (t n) x) atTop (𝓝 (mask D x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨z,hz,hxz⟩ := Metric.mem_closure_iff.mp (Smooth.smooth_dense x) (ε/3) he
  filter_upwards [Metric.tendsto_nhds.mp (smooth_zero hD h hs ht hz) (ε/3) he] with n hn
  let S := op hD (s n) (t n)
  have ha : dist (S x) (S z) ≤ dist x z := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact Spatial.heat_contract _ _ _ _
  have hb : dist (mask D z) (mask D x) ≤ dist x z := by
    rw [dist_comm,dist_eq_norm,dist_eq_norm,← map_sub]
    exact mask_bound _ _
  have hc : dist (S z) (mask D z) < ε/3 := hn
  exact (dist_triangle (S x) (S z) (mask D x)).trans_lt
    (by linarith [dist_triangle (S z) (mask D z) (mask D x)])


lemma time_shift (hD : ValidDomain D) (hr : r ≤ s) (ha : a ≤ b)
    (he : (s:ℝ)-r = (b:ℝ)-a) (x : H) : op hD r s x = op hD a b x := by
  have e : r < s ↔ a < b := by
    rw [← NNReal.coe_lt_coe,← NNReal.coe_lt_coe (r₁:=a),← sub_pos,he,sub_pos]
  by_cases h : r < s
  · apply Lp.ext
    filter_upwards [formula hD h x,formula hD (e.mp h) x] with y h1 h2
    rw [h1,h2,he]
  simp only [op,Spatial.heat,dite_eq_right h,dite_eq_right (mt e.mpr h)]

lemma time_modulus (hD : ValidDomain D) (hr : r ≤ s) (hs : s < t) (x : H)
    (hx : r < s ∨ mask D x = x) :
    dist (op hD r s x) (op hD r t x) ≤ dist (mask D x) (op hD s t x) := by
  let a := r+(t-s)
  have hu : (a:ℝ) = (r:ℝ) + ((t:ℝ)-s) := by rw [show a = r+(t-s) from rfl,
    NNReal.coe_add,NNReal.coe_sub hs.le]
  have h₁ : r ≤ a := le_self_add
  have h₂ : a ≤ t := NNReal.coe_le_coe.mp (by linarith [NNReal.coe_le_coe.mpr hr])
  have hm : op hD r s x = op hD r s (mask D x) := by
    rcases hx with hx|hx
    · exact (restrict hD hx x).symm
    rw [hx]
  rw [hm,← op_comp hD h₁ h₂ x,time_shift hD h₁ hs.le (by linarith) x,
    time_shift hD h₂ hr (by linarith) (op hD s t x),dist_eq_norm,dist_eq_norm,← map_sub]
  exact Spatial.heat_contract _ _ _ _

theorem time_limit (hD : ValidDomain D) (x : H) (hr : r ≤ t)
    (hx : r < t ∨ mask D x = x) {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝 t))
    (hu' : ∀ᶠ n in atTop, r ≤ u n) :
    Tendsto (fun n => op hD r (u n) x) atTop (𝓝 (op hD r t x)) := by
  let l := fun n => min (u n) t
  let d := fun n : ℕ => (1/((n:ℝ)+1)).toNNReal
  let v := fun n => if u n = t then t + d n else max (u n) t
  have hlt : Tendsto l atTop (𝓝 t) := by simpa [l] using hu.min (tendsto_const_nhds (x:=t))
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d,Function.comp_def] using
      (continuous_real_toNNReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto v atTop (𝓝 t) := by
    have ha : Tendsto (fun n => t+d n) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x:=t)).add hd
    have hb : Tendsto (fun n => max (u n) t) atTop (𝓝 t) := by
      simpa using hu.max (tendsto_const_nhds (x:=t))
    intro A hA
    change ∀ᶠ n in atTop, v n ∈ A
    filter_upwards [ha.eventually (eventually_mem_set.mpr hA),hb.eventually (eventually_mem_set.mpr hA)] with n hn hm
    change v n ∈ A
    unfold v
    split
    · exact hn
    exact hm
  have hl (n) : l n < v n := by
    unfold l v
    rcases lt_trichotomy (u n) t with h|h|h
    · rwa [ite_eq_right h.ne,min_eq_left h.le,max_eq_right h.le]
    · rw [ite_eq_left h,h,min_self]
      exact lt_add_of_pos_right _ (Real.toNNReal_pos.mpr (by positivity))
    rwa [ite_eq_right h.ne',min_eq_right h.le,max_eq_left h.le]
  have hgood : ∀ᶠ n in atTop, r < u n ∨ mask D x = x := by
    rcases hx with h|h
    · exact (hu.eventually (lt_mem_nhds h)).mono fun _ hn => Or.inl hn
    exact Eventually.of_forall fun _ => Or.inr h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (diagonal_mask hD x hl hlt hv) ε hε,hu',hgood]
    with n hn hu₁ hu₂
  rcases lt_trichotomy (u n) t with h|h|h
  · simp only [l,v,ite_eq_right h.ne,min_eq_left h.le,max_eq_right h.le] at hn
    exact (time_modulus hD hu₁ h x hu₂).trans_lt ((dist_comm _ _).trans_lt hn)
  · rwa [h,dist_self]
  simp only [l,v,ite_eq_right h.ne',min_eq_right h.le,max_eq_left h.le] at hn
  rw [dist_comm]
  exact (time_modulus hD hr h x hx).trans_lt ((dist_comm _ _).trans_lt hn)

end OrderChain.Analytic
#check OrderChain.Analytic.time_limit
#print axioms OrderChain.Analytic.time_limit
