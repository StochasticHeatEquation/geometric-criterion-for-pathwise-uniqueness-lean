import Unified.Theory05.ProductWindow

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] (W : WhiteNoise P F)
  {K : Field Ω} (p : PredictableField F K) (l : LocallySquareIntegrable P K)
  (B : Fin d → NoiseSet) {δ : ℝ≥0}

theorem products_at (sc : Scalar W) (reg : ContinuousEnergy F P)
    (he : Tilt.Ends K δ) (hf : ∀ t ω, pathEnergy K t ω ≠ ∞)
    {R : ℝ} (hb : ∀ t ≤ δ, ∀ ω, energy K t ω ≤ R)
    (hm : Martingale (cap (likelihood W p l) δ) F P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) :
    let Z := cap (likelihood W p l) δ
    let M := shifted W B K
    (∀ i, Martingale (fun t ω => Z t ω * stoppedProcess (M i) τ t ω) F P) ∧
    ∀ i j, Martingale (fun t ω => Z t ω * stoppedProcess
      (fun s x => M i s x * M j s x - clock B i j s) τ t ω) F P := by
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
  have hr := shifted_regular reg W B p l (fun ω => ENNReal.ofReal (likelihood W p l δ ω))
  exact hd.stop_products hm.1 hp (fun i => (hr i).1) (fun i => (hr i).2)
    (mask_continuous reg B)
    (Tilt.exponential B p l W sc reg hf hu δ (Tilt.cap_likelihood W p l he)) hτ

/-- Select exactly the original joint Walsh localization sequence, independent
of i,j. The perturbed likelihoods have their own L² bounds on each horizon. -/
theorem Joint.products (hj : Joint W B K (localIntegral W p l))
    (sc : Scalar W) (reg : ContinuousEnergy F P)
    (he : Tilt.Ends K δ) (hf : ∀ t ω, pathEnergy K t ω ≠ ∞)
    {R : ℝ} (hb : ∀ t ≤ δ, ∀ ω, energy K t ω ≤ R) :
    ProductLaw (cap (likelihood W p l) δ) (shifted W B K) B F P := by
  have hl := Joint.exponentials W p l hj reg Grid.real_ito δ
  have hm := (true_density W p l δ hb hl).1
  obtain ⟨τ,hτ,_⟩ := hj
  exact ⟨τ,hτ,fun n => products_at W p l B sc reg he hf hb hm (hτ.isStoppingTime n)⟩

#print axioms products_at
#print axioms Joint.products
end Theory05.Walsh
