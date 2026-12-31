import Unified.Theory05.ProbeWave
import Unified.Theory05.ProductJoint

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

open Unified
variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} (p : PredictableField F K) (l : LocallySquareIntegrable P K)
  (B : Fin d → NoiseSet) {δ : ℝ≥0}

theorem probe_tests (sc : Scalar W) (reg : ContinuousEnergy F P)
    (he : Tilt.Ends K δ) (hf : ∀ t ω, pathEnergy K t ω ≠ ∞)
    {R : ℝ} (hb : ∀ t ≤ δ, ∀ ω, energy K t ω ≤ R) :
    let D := likelihood W p l δ
    IsProbabilityMeasure (law P D) ∧ WhiteTests (shifted W B K) B F (law P D) := by
  have hj := joint_of_scalar W p l sc B
  have hl := Joint.exponentials W p l hj reg Grid.real_ito δ
  have hm := (true_density W p l δ hb hl).1
  have hp := ae_of_all P (positive W p l δ)
  have hz : cap (likelihood W p l) δ 0 =ᵐ[P] fun _ => 1 :=
    EventuallyEq.of_eq (by simp [cap,initial])
  have hc : cap (cap (likelihood W p l) δ) δ = cap (likelihood W p l) δ := by
    funext t
    simp [cap]
  have ht : cap (likelihood W p l) δ δ = likelihood W p l δ := by simp [cap]
  have hn : ∀ᵐ ω ∂P, 0 ≤ cap (likelihood W p l) δ δ ω := by
    rw [ht]
    exact hp.mono fun _ hw => hw.le
  have hd := terminal_density hm δ hz hn
  rw [hc,ht] at hd
  have hu (t ω) : energy K t ω ≤ R := by
    rw [he.cap_energy t]
    exact hb _ (min_le_right ..) _
  have ha := fun i => (shifted_regular reg W B p l (fun ω =>
    ENNReal.ofReal (likelihood W p l δ ω)) i).1
  have := hd.probability
  refine ⟨hd.probability,ha,fun c => Locally.of_prop ?_⟩
  have hy : Adapted F (project (shifted W B K) c) :=
    fun t => Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (ha i t)
  apply Tilt.probe_wave hy
  intro a
  exact hd.transfer (hd.weighted (Y := probe (project (shifted W B K) c) (quad (clock B) c) a)
    (fun t => ((measurable_const.mul (hy t)).sub measurable_const).exp)
    (Tilt.exponential B p l W sc reg hf hu δ (Tilt.cap_likelihood W p l he) c a))

theorem short_probes (sc : Scalar W) (reg : ContinuousEnergy F P)
    {A : ℝ → ℝ} (ha : Continuous A) (hs : HasCompactSupport A)
    {u : Paths.Field Ω} (hu : Paths.PredictableField F.predictable u)
    {γ : ℝ} (hg : γ ≤ 1) (N : ℝ) (δ : ℝ≥0) :
    let K := kernel A u γ N δ
    let pk := kernel_pred ha.measurable hu γ N δ
    let lk := kernel_local P ha hs u hg N δ
    let Z := likelihood W pk lk
    IsProbabilityMeasure (law P (Z δ)) ∧ WhiteTests (shifted W B K) B F (law P (Z δ)) :=
  probe_tests W _ _ B sc reg (Tilt.ends A u γ N δ)
    (Tilt.kernel_finite ha hs u hg N δ) (bound ha hs u hg N δ)

#print axioms short_probes
end Theory05.Walsh
