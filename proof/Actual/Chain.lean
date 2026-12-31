import Actual.Boxes
import Actual.Recovery

open MeasureTheory Set SheTheorem Unified Unified.Mild Unified.Gaussian SHEClosed.Joint
  SHEClosed.Conditional Filter
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {v : Paths.Field Ω} {a γ : ℝ} {H : ℝ≥0 → Test → Ω → ℝ}

def second (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) : ℝ →ᵇ ℝ :=
  (⟨⟨deriv (deriv f), (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp hf).2).2.continuous⟩,
    f.hasCompactSupport.deriv.deriv⟩ : C_c(ℝ,ℝ)).toBoundedContinuousFunction

/-- The identity for the constant one is a consequence, including the actual
noise term at that test. It need not be assumed at any finite stage. -/
theorem averaged_one {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} (hx : Paths.WeakData P F a μ X v)
    (hm : ∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = total μ H ω t) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ)) = μ.toMeasure.real univ + H t.toNNReal (flat 1) ω := by
  filter_upwards [hm,ae_all_iff.mpr (fun n : ℕ => weak_current_pair hx n)] with ω hw hp
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => (ae_restrict_iff' measurableSet_Ioc).mp (hp n))]
    with t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_gt t
  rw [← show (X t.toNNReal ω).toMeasure.real univ =
    μ.toMeasure.real univ + H t.toNNReal (flat 1) ω from hw t.toNNReal]
  simpa [pair] using (ht n ⟨ht',by simpa using hn.le⟩ (fun _ => (1:ℝ))).symm

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)]
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace (E × ℝ)]
    [OpensMeasurableSpace ((E × (ℕ → ℝ)) × ℝ)]

/-- The prelimit equation uses only compact smooth tests and the actual
predictable fields. The sole convergence of stochastic integrals supplied
here is the joint-in-law conclusion of approximating-integral. -/
theorem scheme_chain
    (X : ∀ n, Ωn n → E) (Z : Ω → E) (read : E → ℝ≥0 → ℝ → ℝ≥0)
    (Dn : ∀ n, Ωn n → ℕ → ℝ) (D : Ω → ℕ → ℝ)
    (μ : FiniteMeasure ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (N : ∀ n, Ωn n → Measure Stable.Point) (ν : ℕ → Measure Stable.Point)
    (u : ∀ n, Paths.Field (Ωn n)) (b : Scheme a) (hg : 1/a ≤ γ) (hg' : γ < 1)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (h : Realized P F a (amplitude b γ v) H)
    (hr : L1Read read)
    (he : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      read (Z ω) t.toNNReal =ᵐ[volume] v t.toNNReal ω)
    (Fn : ∀ n, Filtration ℝ≥0 (mn n)) (hu : ∀ n, Paths.PredictableField (Fn n).predictable (u n))
    (hen : ∀ n, ∀ᵐ ω ∂Pn n, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      read (X n ω) t.toNNReal =ᵐ[volume] u n t.toNNReal ω)
    (hbox : ∀ n, (∀ᵐ ω ∂Pn n, Boxes (k n) (N n ω)) ∧ Boxes (k n) (ν n))
    (hpre : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ n, ∀ᵐ ω ∂Pn n,
      ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (u n t.toNNReal ω y : ℝ) * f y) = (∫ y, HeatStart.evolve μ (1 / (k n : ℝ)) y * f y) +
        1/2 * (∫ s in Ioc (0:ℝ) t, ∫ y, (u n s.toNNReal ω y : ℝ) * deriv (deriv f) y) +
        finiteTrace (N n) (ν n) (marked b γ (k n) (u n)) f.toBoundedContinuousFunction ω t)
    (law : ApproxLaw Pn P X Z Dn D
      (fun n => finiteNoise (N n) (ν n) (marked b γ (k n) (u n))) H) :
    Averaged P μ v H ∧
    (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      (∫ y, (v t.toNNReal ω y : ℝ)) = μ.toMeasure.real univ + H t.toNNReal (flat 1) ω) ∧
    ∃ Y : Paths.Process Ω, Paths.WeakData P F a μ Y v ∧
      (∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure.real univ = total μ H ω t) ∧
      (∀ f, IsTest f → Integrable f (μ : Measure ℝ) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Integrable f (Y t ω : Measure ℝ) ∧
        Integrable (deriv (deriv f)) (Y t ω : Measure ℝ) ∧
        IntegrableOn (drift Y f ω) (Ioc 0 (t : ℝ)) volume ∧
        pair (Y t ω) f = pair μ f + (1/2 : ℝ) * (∫ s in Ioc (0 : ℝ) (t : ℝ), drift Y f ω s)
          + H t (fun z => f z.2) ω) ∧
      ∀ R : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => R t ω)) →
        Paths.RepresentsLeft P R v → ∀ᵐ ω ∂P, ∀ t, Y t ω = R t ω := by
  have ha : 0 < a := by
    rcases h with ⟨ha,_⟩ | ⟨α,_,ha,_⟩
    · rw [ha]; norm_num
    · rw [ha]; exact zero_lt_one.trans α.property.1
  have hg0 := (div_nonneg zero_le_one ha.le).trans hg
  have hav : Averaged P μ v H := by
    intro f hf
    refine averaged_actual X Z read Dn D μ f.toBoundedContinuousFunction (second f hf) k hk
      N ν u b hg hg' hv hl h hr he (fun n => finite_on_boxes b hg0 hg'.le (hu n)
        (hbox n).1 (hbox n).2 _) ?_ law
    intro n
    filter_upwards [hpre f hf n,hen n] with ω hp he'
    have eq (φ : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), pairing read φ (X n ω) t =
        ∫ y, (u n t.toNNReal ω y : ℝ) * φ y := by
      filter_upwards [he'] with s hs
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      rw [hy]
    filter_upwards [hp,eq f.toBoundedContinuousFunction,ae_restrict_mem measurableSet_Ioi]
      with t h1 h2 ht
    rw [h2,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq (second f hf)))]
    exact h1
  obtain ⟨Y,hY,hm,hy,huniq⟩ := reconstruct hv hl h (realized_tests hg hg' hv hl h) hav
  exact ⟨hav,averaged_one hY hm,Y,hY,hm,equation hY hl hy,huniq⟩

end SHEClosed.Actual
