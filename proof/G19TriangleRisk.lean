import G19TriangleData
import DotRecordedLaw

open MeasureTheory Set Filter Unified Unified.Mild Unified.Stable SheTheorem
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual SHEClosed.Actual.PathSpace
open SHEClosed.Actual.Limit DotIntegrals.Recorded
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Triangle.Slab

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {E : Type*} {X : Ω → E} {q : E → Plane → ℝ} {a : Paths.Field Ω}
    {N : ℕ} {idx : Record} {R : E → ArrayR} {g : Test} {ε : ℝ} {d η : ℝ≥0∞}

def tested (g : Test) (q : E → Plane → ℝ) (x : E) (z : Plane) :=
  g (z.1.toNNReal,z.2) * q x z

def profile (v : Paths.Field Ω) (w : Ω) (z : Plane) := (v z.1.toNNReal w z.2 : ℝ)

theorem test_rep (g : Test) (hx : ∀ᵐ w ∂P, q (X w) =ᵐ[Clock.spaceTime N] profile a w) :
    ∀ᵐ w ∂P, tested g q (X w) =ᵐ[Clock.spaceTime N] tested g (profile a) w := by
  filter_upwards [hx] with w hw
  filter_upwards [hw] with z hz
  simp only [tested,hz]

theorem test_meas (hg : Good g) (h : Paths.PredictableField F.predictable a)
    (w : Ω) : Measurable (tested g (profile a) w) := by
  have hm : Measurable (fun z : Plane => a z.1.toNNReal w z.2) :=
    (SHEClosed.Weighted.field_measurable F h).comp (measurable_const.prodMk measurable_id)
  exact (hg.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).mul
    (NNReal.continuous_coe.measurable.comp hm)

theorem test_eq (a : Paths.Field Ω) (g : Test) :
    Gaussian.integrand 1 a g = sample (tested g (profile a)) := by
  funext s w y
  simp [Gaussian.integrand,sample,tested,profile]

theorem white_risk_actual {W : WhiteNoise P F} (h : Gaussian.Multiplier W 1 a)
    (ha : WhiteRecord W idx (R ∘ X)) (hg : Good g)
    (hx : ∀ᵐ w ∂P, q (X w) =ᵐ[Clock.spaceTime N] profile a w)
    (he : 0 < ε) (hd : d ≤ 1) (hb : whiteModulus ε d ≤ η) :
    Risk P 2 N idx X R (tested g q) (h.noise N g) ε η d := by
  have hfield := test_eq a g
  have hp : PredictableField F (sample (tested g (profile a))) :=
    test_eq a g ▸ Gaussian.predictable_integrand h.predictable 1 hg.1
  have hl : LocallySquareIntegrable P (sample (tested g (profile a))) :=
    test_eq a g ▸ h.testLocal hg
  refine white_error ha (test_rep g hx) (test_meas hg h.predictable) hp hl ?_ he hd hb
  apply EventuallyEq.of_eq
  funext w
  simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
  congr 2

theorem marked_risk_actual {b : Stable.Index} {D : MarkedPRM b P F}
    {I : ℝ≥0 → Ω → ℝ} (h : Compensated D (timeMarkField 1 a g) I)
    (p : Paths.PredictableField F.predictable a)
    (ha : StableRecord D idx (R ∘ X)) (hg : Good g)
    (hx : ∀ᵐ w ∂P, q (X w) =ᵐ[Clock.spaceTime N] profile a w)
    (he : 0 < ε) (hd : modulus ε (BridgeScale.C b * d^b.val + d) ≤ η) :
    Risk P b.val N idx X R (tested g q) (I N) ε η d := by
  have hp : PredictableField F (sample (tested g (profile a))) :=
    test_eq a g ▸ Gaussian.predictable_integrand p 1 hg.1
  have hi : Compensated D (lift positive (tested g (profile a))) I := by
    convert h using 1
    funext z
    simp [lift,positive,tested,profile,timeMarkField]
  exact jump_error ha (test_rep g hx) (test_meas hg p) hp hi EventuallyEq.rfl he hd

variable [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)]
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Xn : ∀ n, Ωn n → E} {k : ℕ → ℕ} {π : E → Space × Space}

namespace Range

def expand (r : Range) (N : ℕ) (q : E → r.V N) (X : Ω → E) (w : Ω) := (X w,q (X w))

variable (r : Range)

theorem test_read (N : ℕ) (hg : Good g) :
    Read r.α N (tested g (fun x : E × r.V N => ⇑x.2)) := by
  letI : Fact (1 ≤ ENNReal.ofReal r.α) := ⟨ENNReal.one_le_ofReal.mpr r.ha.le⟩
  obtain ⟨C,hC⟩ := hg.2
  exact read_lp (N:=N) r.ha.le (f:=fun x : E × r.V N => x.2) continuous_snd
    (hg.1.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
    (fun z => hC _)

theorem law_of_risks (N : ℕ) (hg : Good g)
    (hc : Continuous π) (hk : Tendsto k atTop atTop)
    (law : TendstoInDistribution Xn atTop X Pn P) (hr : Continuous R)
    {I : ∀ i, Ωn i → ℝ} {L : Ω → ℝ}
    (mi : ∀ i, AEMeasurable (I i) (Pn i)) (ml : AEMeasurable L P)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ d : ℝ≥0∞, 0 < d ∧
      (∀ i, Risk (Pn i) r.α N idx (r.expand N (r.truncated N (k i) ∘ π) (Xn i))
        (R ∘ Prod.fst) (tested g (fun x : E × r.V N => ⇑x.2)) (I i) ε η d) ∧
      Risk P r.α N idx (r.expand N (r.amplitude N ∘ π) X)
        (R ∘ Prod.fst) (tested g (fun x : E × r.V N => ⇑x.2)) L ε η d) :
    TendstoInDistribution (fun i w => (Xn i w,I i w)) atTop
      (fun w => (X w,L w)) Pn P := by
  have h := r.joined N hc hk law
  have e := graph_law h (Y:=I) (Y':=L) mi ml
    (proxies h (r.test_read (E:=E) N hg) (hr.comp continuous_fst) hs)
  exact e.continuous_comp (show Continuous (fun x : (E × r.V N) × ℝ =>
    (x.1.1,x.2)) from continuous_fst.fst.prodMk continuous_snd)

end Range
end SHEUnified.Group19.Triangle.Slab
end
