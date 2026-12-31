import L36Visits.Uniform

/- Literal observations under the ordinary law. The order of the
two solutions identifies the integrands with the difference measure
on a single full-measure event for every time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair
open Local16
open Local17.Physical (powerIndex)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
universe w j i
variable {α γ H C₂ c C R B U : ℝ}
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

open G23.Sampling (zoom)
open Laplace30 (Regularization Vanishing)
namespace Paper

def reading (t : Trial.{w} α γ) (s : ℝ≥0) (E : Set t.Ω) (r : ℝ) : ℝ :=
  ∫ ω in E, ((t.X s ω).toMeasure - (t.Y s ω).toMeasure).real (Metric.ball (0:ℝ) r) ∂t.P

theorem reading_eq (t : Trial.{w} α γ) (s : ℝ≥0) (E : Set t.Ω) (r : ℝ) :
    (∫ ω in E, Z t.X t.Y s (ball 0 r) ω ∂t.P) = reading t s E r := by
  have p := pair_of_paths (b:=t.b) t.x t.y
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae p.ord] with ω ho
  rw [Z,diff_eq (ho s),L11.open_ball]
  rfl

theorem zero (t : Trial.{w} α γ) (hz : total t.ν = 0) :
    (∀ᵐ ω ∂t.P, ∀ s, t.X s ω = t.Y s ω) ∧
      ∀ s E r, reading t s E r = 0 := by
  have h := identical_zero (b:=t.b) t.x t.y hz
  refine ⟨h,?_⟩
  intro s E r
  rw [← reading_eq]
  exact observations_vanish h s _ E

def result (t : Trial.{w} α γ) (H C₂ c C R B U : ℝ) (S : Set Slot) (e : ℝ) : Prop :=
  ((∫ z, heatKernel (2*H+4) z ∂t.μ.toMeasure) ≤ C₂ →
    c*total t.ν-e ≤ reading t 1 {ω | (∫ z, heatKernel H z ∂(t.Y 1 ω).toMeasure) ≤ C ∧
      c ≤ (t.X 1 ω).toMeasure.real (Metric.ball 0 1)} 1) ∧
  ∀ v ∈ S, (∫ z, heatKernel H z ∂t.μ.toMeasure) ≤ C →
    B*v.2.val*total t.ν-e ≤ reading t v.1.val
      {ω | (t.Y v.1.val ω).toMeasure.real (Metric.ball 0 R) ≤ U*v.2.val ∧
        (∫ z, heatKernel 2 z ∂(t.Y v.1.val ω).toMeasure) ≤ U} (R/4)

theorem result_of_claims {t : Trial.{w} α γ} {S : Set Slot} {e : ℝ}
    (h : UniformVisit.claims t H C₂ c C R B U S e) :
    result t H C₂ c C R B U S e := by
  unfold UniformVisit.claims firstObs secondObs unit core at h
  simp_rw [reading_eq] at h
  simp only [firstEvent,secondEvent,unit,wide,mass,L11.open_ball,pole_zero] at h
  exact h

def uniform (α γ H C₂ c C R B U : ℝ) : Prop :=
  ∀ S : Set Slot, S.Finite → ∀ u : ℝ, 0 < u → ∀ (M : ℝ) (r : ℕ → Regularization α),
    Vanishing r → ∃ e : ℕ → ℝ, (∀ n, 0 ≤ e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ (n : ℕ) (x : ℝ) (t : Trial.{w} α γ), |x| ≤ M →
        t.b.ξ = (r n).ξ/u^powerIndex α γ → t.b.A = zoom u x (r n).D →
        result t H C₂ c C R B U S (e n)

theorem uniform_of_visits (one : FirstWindow.{w} α γ H C₂ c C)
    (two : SecondWindow.{w} α γ H C R B U) (hc : 0 < c) (hb : 0 < B) :
    uniform.{w} α γ H C₂ c C R B U := by
  intro S hS u hu M r hr
  have he := UniformVisit.tends one two hc hb hS hu M r hr
  exact ⟨_,he.1,he.2,fun n x t hx hξ hA => result_of_claims
    (UniformVisit.all_at_once hc hb (r n) x t hx hξ hA)⟩

end Paper
end Unified.VisitPair
