import FinitePassage.MildProbe
import FinitePassage.Window

open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 600000
noncomputable section
namespace SHEClosed.Actual.Passage
open SheTheorem Stable Limit Driven PathSpace Slice

open PathSpace.Group08 Group17.StableArray
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Fn : ∀ n, Filtration ℝ≥0 (mn n)} {F : Filtration ℝ≥0 m} [F.IsComplete P]
    [F.IsRightContinuous] {v : Paths.Field Ω} {α δ : Index} {a γ : ℝ} {k : ℕ → ℕ}
    {Z : Ω → Space} {X : ∀ n, Ωn n → Space} {u : ∀ n, Paths.Field (Ωn n)}
    {H : ℝ≥0 → Test → Ω → ℝ} {μ : FiniteMeasure ℝ}

def Identity (P : Measure Ω) (μ : FiniteMeasure ℝ) (v : Paths.Field Ω)
    (H : ℝ≥0 → Test → Ω → ℝ) : Prop :=
  Averaged P μ v H ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ)) = μ.toMeasure.real univ + H t.toNNReal (flat 1) ω)

theorem Identity.test (h : Identity P μ v H) (f : ℝ → ℝ)
    (hf : Gaussian.IsTest f ∨ f = fun _ => 1) :
    Good (fun z => f z.2) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
        (∫ y, (v t.toNNReal ω y : ℝ) * f y) = (∫ y, f y ∂μ) +
          1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (v s.toNNReal ω y : ℝ) * deriv (deriv f) y) +
          H t.toNNReal (fun z => f z.2) ω := by
  rcases hf with hf|rfl
  · let φ : C_c(ℝ,ℝ) := ⟨⟨f,hf.1.continuous⟩,hf.2⟩
    exact ⟨flat_good φ.toBoundedContinuousFunction,h.1 φ hf.1⟩
  refine ⟨flat_good 1,?_⟩
  have he : flat (1 : ℝ →ᵇ ℝ) = (fun _ => 1) := rfl
  simpa [he] using h.2

variable {N : ∀ n, Ωn n → Measure Point} {ν : ℕ → Measure Point}
    {Dn : ∀ n, Ωn n → ArrayR} {A : Ω → ArrayR} {b : Scheme a}

theorem average_of_mild (hp : ∀ n, 0 < k n) (hk : Tendsto k atTop atTop)
    (h : Admissible a γ)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hb : ∀ n, (∀ᵐ ω ∂Pn n, Boxes (k n) (N n ω)) ∧ Boxes (k n) (ν n))
    (eq : ∀ n, StageMild (Pn n) μ (k n) (N n) (ν n) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (hi : Realized P F a (amplitude b γ v) H)
    (law : ApproxLaw Pn P X Z Dn A
      (fun n => finiteNoise (N n) (ν n) (marked b γ (k n) (u n))) H) :
    Identity P μ v H := by
  have avg (f g : ℝ →ᵇ ℝ) (hfg : Probe f g) :
      ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
        (∫ y, (v t.toNNReal ω y : ℝ) * f y) = (∫ y, f y ∂μ) +
          1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (v s.toNNReal ω y : ℝ) * g y) +
          H t.toNNReal (flat f) ω := by
    refine averaged_actual X Z read Dn A μ f g k hk N ν u b h.power h.sub hv
      (represented_local coords hz hv) hi coords.toL1Read hz
      (fun n => finite_on_boxes b h.range.1 h.range.2 (hu n) (hb n).1 (hb n).2 f) ?_ law
    intro n
    have hpre := mild_probe (hp n) h.range.1 h.range.2 (hu n) (hb n).1 (hb n).2 (eq n) f g hfg
    filter_upwards [hpre,hx n] with ω hp he'
    have eq (φ : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), pairing read φ (X n ω) t =
        ∫ y, (u n t.toNNReal ω y : ℝ) * φ y := by
      filter_upwards [he'] with s hs
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      rw [hy]
    filter_upwards [hp,eq f,ae_restrict_mem measurableSet_Ioi]
      with t h1 h2 ht
    rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))]
    exact h1
  constructor
  · intro f hf
    exact avg f.toBoundedContinuousFunction (second f hf) (Or.inr ⟨f,hf,rfl,rfl⟩)
  simpa using avg 1 0 (Or.inl ⟨rfl,rfl⟩)

/-- For the original weak formulation one only has to supply smooth tests.
The same ramp laws identify the mass by cutoff. -/
theorem average_of_weak (hk : Tendsto k atTop atTop) (h : Admissible a γ)
    (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hx : ∀ n, represents (Pn n) read (X n) (u n))
    (hb : ∀ n, (∀ᵐ ω ∂Pn n, Boxes (k n) (N n ω)) ∧ Boxes (k n) (ν n))
    (eq : ∀ n, StageEq (Pn n) μ (k n) (N n) (ν n) b γ (u n))
    (hv : Paths.PredictableField F.predictable v) (hz : represents P read Z v)
    (hi : Realized P F a (amplitude b γ v) H)
    (law : ApproxLaw Pn P X Z Dn A
      (fun n => finiteNoise (N n) (ν n) (marked b γ (k n) (u n))) H) :
    Identity P μ v H := by
  have hr := scheme_chain X Z read Dn A μ k hk N ν u b h.power h.sub hv
    (represented_local coords hz hv) hi coords.toL1Read hz Fn hu hx hb
    (fun f hf n => eq n f hf) law
  exact ⟨hr.1,hr.2.1⟩

end SHEClosed.Actual.Passage

#check @SHEClosed.Actual.Passage.Identity
#print axioms SHEClosed.Actual.Passage.Identity
#check @SHEClosed.Actual.Passage.Identity.test
#print axioms SHEClosed.Actual.Passage.Identity.test
#check @SHEClosed.Actual.Passage.average_of_mild
#print axioms SHEClosed.Actual.Passage.average_of_mild
#check @SHEClosed.Actual.Passage.average_of_weak
#print axioms SHEClosed.Actual.Passage.average_of_weak
