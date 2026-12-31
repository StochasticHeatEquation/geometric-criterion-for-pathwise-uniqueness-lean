import Actual.Joined
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace
variable {j : ℕ → ℕ} (hp : ∀ n, 0 < j n) (hj : Tendsto j atTop atTop)
    {i : ℕ} {c : Node}

include hj in
theorem cut_weight (δ : Index) (z : ℝ) :
    ∀ᶠ n in atTop, weight (truncated δ (hp n)) z = positive z := by
  by_cases hz : 0 < z
  · have ht : Tendsto (fun n => (j n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
    filter_upwards [ht.eventually (eventually_ge_atTop z),
      ht.eventually (eventually_ge_atTop (1/z))] with n hn hn'
    have hk := hp n
    have he : z ∈ (truncated δ (hp n)).S :=
      ⟨(div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_le_iff₀ hz).mp hn'), hn⟩
    rw [weight,indicator_of_mem he,positive,max_eq_left hz.le]
    rfl
  filter_upwards with n
  have hk := hp n
  have he : z ∉ (truncated δ (hp n)).S :=
    fun h => hz (lt_of_lt_of_le (by positivity : 0 < 1/(j n:ℝ)) h.1)
  rw [weight,indicator_of_notMem he,positive,max_eq_right (le_of_not_gt hz)]

include hj in
theorem cut_approx (δ : Index) (F : Filtration ℝ≥0 m) (i : ℕ) (hc : 2 ≤ c.1) :
    Approx δ F (atom positive i c (fun _ => 1))
      (fun n => atom (weight (truncated δ (hp n))) i c (fun _ => 1)) := by
  refine ⟨fun _ => cell_window _ hc i,?_,?_⟩
  · intro n z
    by_cases hz : z.2.2.2 ∈ (truncated δ (hp n)).S
    · unfold atom lift weight positive
      rw [indicator_of_mem hz,max_eq_left (show 0 ≤ z.2.2.2 from ((truncated δ (hp n)).limits _ hz).1)]
      exact le_refl _
    simp [atom,lift,weight,hz]
    positivity
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [cut_weight hp hj δ z.2.2.2] with n hn
  simp only [atom,lift,hn]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM δ P F)

include hj in
theorem stable_coordinate (q : ℕ) :
    TendstoInMeasure P (fun n ω => raw D (truncated δ (hp n)) ω q) atTop
      (fun ω => stable D ω q) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  cases hq : Encodable.decode (α:=ℕ × Node) q with
  | none =>
    simp only [Limit.raw,stable,coordinates,hq]
    simp [hε.not_ge]
  | some z =>
    obtain ⟨i,c⟩ := z
    by_cases hc : 2 ≤ c.1
    · have hi := (stable_rect D i c hc).choose_spec
      have ht := (D.approx_iff hi.localCost hi.predictable (cut_approx hp hj δ F i hc) _).mpr
        hi.isIntegral (stop i c) _ (half_pos hε)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) (fun n => measure_mono ?_)
      intro ω hw
      refine ⟨_,le_refl (stop i c),(half_lt_self hε).trans_le ?_⟩
      rw [cell_value D _ hc (le_refl (stop i c))]
      simp only [mem_ofPred_eq,Limit.raw,stable,coordinates,hq,ite_eq_left hc,dite_eq_left hc,Real.norm_eq_abs] at hw
      exact hw
    simp only [Limit.raw,stable,coordinates,hq,ite_eq_right hc]
    simp [hε.not_ge]

end SHEClosed.Actual.Tight
