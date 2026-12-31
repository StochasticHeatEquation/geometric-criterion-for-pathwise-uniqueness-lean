import Unified.DotTakeover.GroupSegmentUniform

/- Select one exponent before the stochastic basis, all starts and the mesh.
   It is admissible both for the segment moment and the dyadic log product. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.DotTakeover.Segment
open Unified.Local16
open Unified.Local16.ClockRoot (Driver)
open SHEClosed.Conditional (Scheme)
open SHEClosed.Joint (scaling)
open Unified.Local17.Physical (FM)
open SHEClosed.Actual.Tight.Series (OrderedPaths)
universe z

def prefixExponent (p K : ℝ) : ℝ := min (p/8) (min (1/2) (1/(2*K)))

theorem prefixExponent_spec {p K : ℝ} (hp : 0 < p) (hK : 0 < K) :
    let e := prefixExponent p K
    0 < e ∧ e < 1 ∧ 2*K*e ≤ 1 ∧ 0 < 4*e ∧ 4*e < p := by
  let e := prefixExponent p K
  change 0 < e ∧ e < 1 ∧ 2*K*e ≤ 1 ∧ 0 < 4*e ∧ 4*e < p
  have he : 0 < e := by
    unfold e prefixExponent
    exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have h₁ : e ≤ p/8 := min_le_left _ _
  have h₂ : e ≤ min (1/2) (1/(2*K)) := min_le_right _ _
  have h₃ := (le_min_iff.mp h₂).1
  have h₄ := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (le_min_iff.mp h₂).2
  exact ⟨he,by linarith,by rw [mul_comm (2*K)]; exact h₄,
    mul_pos (by norm_num) he,by linarith⟩

theorem price_one_le {p C q : ℝ} (hp : 0 < p) (hC : 0 ≤ C) (hq : q < p) :
    1 ≤ price (unitCost C p) p q := by
  have hu : 0 ≤ unitCost C p := mul_nonneg hC
    (inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hp).le))
  have hd : 0 < 1-(2:ℝ)^(q-p) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hq))
  rw [price,← div_eq_mul_inv,le_div_iff₀ hd,one_mul]
  exact (sub_le_self _ (by positivity)).trans
    (le_add_of_nonneg_right (mul_nonneg hu (by positivity)))

/-- The output of stable_ordered or gaussian_ordered supplies the
    all-time order for exactly the two selected initial measures. -/
theorem order_from_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Type} {M : I → FM} {X : I → Paths.Process Ω} {i j : I}
    {d : ℝ} {π : ProbabilityMeasure ℝ}
    (hm : (M j : Measure ℝ) = (M i : Measure ℝ) + ENNReal.ofReal d • (π : Measure ℝ))
    (h : ∀ᵐ w ∂P, OrderedPaths M X w) :
    ∀ᵐ w ∂P, ∀ t, (X i t w : Measure ℝ) ≤ (X j t w : Measure ℝ) := by
  have hlo : (M i : Measure ℝ) ≤ (M j : Measure ℝ) := by
    rw [hm]
    exact Measure.le_add_right le_rfl
  exact h.mono fun _ hw => hw i j hlo

/-- A projection of the original UniformSegments. The same c, p, K and C
    govern the steps, tail and fourth moments simultaneously. -/
theorem UniformSegments.ordered_prefix {a γ : ℝ} (h : UniformSegments.{z} a γ) :
    ∃ c p K C e M : ℝ, 0 < c ∧ 0 < p ∧ 0 < K ∧ 0 ≤ C ∧
      e = prefixExponent p K ∧ M = price (unitCost C p) p (4*e) ∧
      0 < e ∧ e < 1 ∧ 2*K*e ≤ 1 ∧ 0 < 4*e ∧ 4*e < p ∧ 1 ≤ M ∧
      OnPairs.{z} a γ (@fun _ _ Q F Y A =>
        IsProbabilityMeasure Q ∧
        (∀ᵐ w ∂Q, AllSteps Y A (scaling a γ) c K w) ∧
        ∀ J l : ℕ, 1 ≤ l → l ≤ J →
          let f := factor Y A (scaling a γ) c K J l
          Result Q F Y A (scaling a γ) c p K C J l ∧
          Measurable[F (v J (l-1))] f ∧ Integrable (fourth f e) Q ∧
          ∀ G, MeasurableSet[F (v J l)] G →
            (∫ w in G, (f w ^ e)^4 ∂Q) ≤ Q.real G * M) := by
  obtain ⟨c,p,K,C,hc,hp,hK,hC,hs⟩ := h
  let e := prefixExponent p K
  obtain ⟨he,he',hke,he₀,hep⟩ := prefixExponent_spec hp hK
  refine ⟨c,p,K,C,e,price (unitCost C p) p (4*e),hc,hp,hK,hC,rfl,rfl,
    he,he',hke,he₀,hep,price_one_le hp hC hep,?_⟩
  intro Ω m P iP F iF rF Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  obtain ⟨hQ,hsteps,results⟩ := hs Ω P F Z ν d hd π μ hμ ξ hξ S hS hb hf X Y u y hx hy ho
  let : IsProbabilityMeasure (biased P X Y d) := hQ
  refine ⟨hQ,hsteps,?_⟩
  intro J l hl hj
  have r := results J l hl hj
  exact ⟨r,r.measurable,(r.moment e he₀ hep).1,fun _ hG => r.moment_event he₀ hep hG⟩

end Unified.DotTakeover.Segment
