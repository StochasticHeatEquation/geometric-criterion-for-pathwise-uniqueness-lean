import Actual.Read
open MeasureTheory Set SheTheorem Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {v : Paths.Field Ω} {a γ : ℝ} {H : ℝ≥0 → Test → Ω → ℝ}

/-- Both alternatives specify the stochastic integral on the given space,
without postulating a weak equation or the existence of a recovered path. -/
def Realized (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsComplete P] [F.IsRightContinuous] (a : ℝ) (u : Paths.Field Ω)
    (H : ℝ≥0 → Test → Ω → ℝ) :=
  (a = 2 ∧ ∃ (W : WhiteNoise P F) (h : Gaussian.Multiplier W 1 u), H = h.noise) ∨
  ∃ (α : Stable.Index) (D : Stable.MarkedPRM α P F), a = α.val ∧
    ∀ g, Good g → Stable.Compensated D (Stable.timeMarkField 1 u g) (fun t => H t g) ∧
      Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω

theorem realized_white (W : WhiteNoise P F) (b : Scheme 2) (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v) :
    ∃ h : Gaussian.Multiplier W 1 (amplitude b γ v), Realized P F 2 (amplitude b γ v) h.noise :=
  ⟨⟨limit_inputs b (by norm_num) le_rfl hg hg' hv hl⟩,Or.inl ⟨rfl,W,_,rfl⟩⟩

theorem realized_jump {α : Stable.Index} (D : Stable.MarkedPRM α P F) (b : Scheme α.val)
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hv : Paths.PredictableField F.predictable v)
    (hl : LocalField P v) :
    ∃ H, Realized P F α.val (amplitude b γ v) H ∧
      ∀ g, Good g → Stable.Compensated D (Stable.timeMarkField 1 (amplitude b γ v) g) (fun t => H t g) := by
  obtain ⟨I,hi,_⟩ := stable_limit_ramps D b hg hg' hv hl
  exact ⟨fun t g => I g t,Or.inr ⟨α,D,rfl,hi⟩,fun g hg => (hi g hg).1⟩

theorem realized_tests {b : Scheme a} (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (h : Realized P F a (amplitude b γ v) H) : Tests P H := by
  rcases h with ⟨_,W,h,rfl⟩|⟨α,D,rfl,hi⟩
  · exact white_tests h
  · exact stable_tests (limit_inputs b α.property.1 α.property.2.le hg hg' hv hl)
      (fun g t => H t g) hi

def marked {U : Type*} (b : Scheme a) (γ : ℝ) (k : ℕ) (u : Paths.Field U) (ω : U)
    (z : Stable.Point) :=
  (coefficient b γ k z.2.1 (u z.1 ω z.2.1)).toReal * max z.2.2 0

variable {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace (E × ℝ)]
    [OpensMeasurableSpace ((E × (ℕ → ℝ)) × ℝ)]

/-- A fixed spatial test, with g=f'' for a compact smooth test, or (1,0).
The stochastic prelimit is a finite compensated sum. Only the weak equation
a.e. in time is used. The limit law input is approximating-integral. -/
theorem averaged_actual
    (X : ∀ n, Ωn n → E) (Z : Ω → E) (read : E → ℝ≥0 → ℝ → ℝ≥0)
    (Dn : ∀ n, Ωn n → ℕ → ℝ) (D : Ω → ℕ → ℝ)
    (μ : FiniteMeasure ℝ) (f g : ℝ →ᵇ ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (N : ∀ n, Ωn n → Measure Stable.Point) (ν : ℕ → Measure Stable.Point)
    (u : ∀ n, Paths.Field (Ωn n)) (b : Scheme a) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (h : Realized P F a (amplitude b γ v) H)
    (hr : L1Read read)
    (he : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      read (Z ω) t.toNNReal =ᵐ[volume] v t.toNNReal ω)
    (hfinite : ∀ n, FiniteOn (Pn n) (N n) (ν n) (marked b γ (k n) (u n)) f)
    (hpre : ∀ n, ∀ᵐ ω ∂Pn n, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      pairing read f (X n ω) t = (∫ y, HeatStart.evolve μ (1 / (k n : ℝ)) y * f y) +
        1/2 * (∫ s in (0:ℝ)..t, pairing read g (X n ω) s) +
        finiteTrace (N n) (ν n) (marked b γ (k n) (u n)) f ω t)
    (law : ApproxLaw Pn P X Z Dn D
      (fun n => finiteNoise (N n) (ν n) (marked b γ (k n) (u n))) H) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ) * f y) = (∫ y, f y ∂μ) +
        1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (v s.toNNReal ω y : ℝ) * g y) + H t.toNNReal (flat f) ω := by
  have hs := realized_tests hg hg' hv hl h
  have hw := averaged_identity X Z (pairing read f) (pairing read g) _ _ _ _
    (heat_initial μ f k hk) hpre (fun q hq => residual_cont hr hq.le f g)
    (ae_of_all _ fun ω n => residual_int hr (Nat.cast_nonneg n) f g (Z ω))
    (fun n => finite_ramps (hfinite n))
    (horizon_ibp H (fun t => H t (flat f)) f (hs.path f) (hs.zero f) (hs.blocks f))
    (ramp_laws hs law f)
  filter_upwards [hw,he] with ω hw' he'
  have eq (φ : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), pairing read φ (Z ω) t =
      ∫ y, (v t.toNNReal ω y : ℝ) * φ y := by
    filter_upwards [he'] with s hs'
    apply integral_congr_ae
    filter_upwards [hs'] with y hy
    rw [hy]
  filter_upwards [hw',eq f,ae_restrict_mem measurableSet_Ioi] with t h1 h2 ht
  rw [← h2,h1,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le]
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))]
end SHEClosed.Actual
