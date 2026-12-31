import Unified.Theory11.ExternalMarkRaw14
import CellCloud20
import Unified.Theory11.AtomicHilbertVersion14

noncomputable section
open TopologicalSpace MeasureTheory ProbabilityTheory Filter Set Unified.Stable Unified.Tail
open SHEClosed.Actual.Limit SHEUnified.G20Desc Unified.Theory14.Source
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace SHEG14.Selected
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {n : ℕ} {N : Ω → Measure Point} {c : Windows n → Ω → ℕ}

/-- One fixed auxiliary cloud suffices for every rate. -/
def auxIndex : Index := ⟨3/2,by constructor <;> norm_num⟩

theorem external_extension (hn : 0 < n) (law : Law n P F N c) :
    ∃ (R : Measure (Ω × Cloud)) (_hR : IsProbabilityMeasure R)
      (D' : @MarkedPRM (Ω × Cloud) (ambient R) auxIndex (completedLaw R)
        (SHEUnified.G20Desc.completed_probability (P := R)) (usual (together F rainHistory) R)),
      (∀ z : Ω × Cloud, @MarkedPRM.N (Ω × Cloud) (ambient R) auxIndex (completedLaw R)
        (SHEUnified.G20Desc.completed_probability (P := R)) (usual (together F rainHistory) R) D' z = rain z.2) ∧
      Projection (U := Ω × Cloud) (mU := ambient R) (completedLaw R) P Prod.fst ∧
      (∀ᵐ z ∂completedLaw R, N z.1 = select (atomic auxIndex hn) (@MarkedPRM.N (Ω × Cloud) (ambient R) auxIndex (completedLaw R)
        (SHEUnified.G20Desc.completed_probability (P := R)) (usual (together F rainHistory) R) D' z)) ∧
      ∀ t, Measurable[usual (together F rainHistory) R t,F t] (Prod.fst : Ω × Cloud → Ω) := by
  have : StandardBorelSpace Cloud := cloud_standard
  let D := rainPRM auxIndex
  have ref := real_law D hn
  obtain ⟨R,hR,B,he,ho,hc⟩ := Marking.couple (μ:=rate n) (N:=N) (M:=noise D hn)
    (F:=F) (c:=c) (d:=count D hn) D law.meas ref.meas law.version ref.version
    (fun A => (law.poisson A).trans (ref.poisson A).symm) law.disjoint ref.disjoint
    law.past ref.past law.independent
  have mp : Measurable[ambient R,m] (Prod.fst : Ω × Cloud → Ω) :=
    (@measurable_fst Ω Cloud m inferInstance).mono (completion_le R) le_rfl
  have proj : Projection (U := Ω × Cloud) (mU := ambient R) (completedLaw R) P Prod.fst :=
    Projection.mk (mU := ambient R) (R := completedLaw R) (P := P) (ρ := Prod.fst) mp ho
  have past : ∀ t, Measurable[usual (together F rainHistory) R t,F t]
      (Prod.fst : Ω × Cloud → Ω) := fun t =>
    (@measurable_fst Ω Cloud (F t) (rainHistory t)).mono
      (original_le (together F rainHistory) R t) le_rfl
  refine ⟨R, hR, usualPRM (P := R) (F := together F rainHistory) B, ?_, proj, ?_, past⟩
  · change ∀ z : Ω × Cloud, B.N z = rain z.2
    exact he
  change ∀ᵐ z ∂R, N z.1 = select (atomic auxIndex hn) (B.N z)
  filter_upwards [hc] with z hz
  rw [he]
  exact hz

variable {ι E : Type*} [Countable ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {b : HilbertBasis ι ℝ E} {H K : ℝ≥0 → Ω → ℝ → E}
    {T r : ℝ≥0} {M J : ℝ≥0 → Ω → E}

theorem external_physical (hn : 0 < n) (law : Law n P F N c) (b : HilbertBasis ι ℝ E)
    (p : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    ∃ M, HilbertRead n P N b H T M ∧ Noise.Estimates P F M H T 2 1 6400 ∧
      ∀ J, HilbertRead n P N b H T J → ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
  obtain ⟨R,hR,D',_,d,e,f⟩ := external_extension hn law
  letI : @IsProbabilityMeasure (Ω × Cloud) (ambient R) (completedLaw R) :=
    SHEUnified.G20Desc.completed_probability (P := R)
  have hC := usual_complete (together F rainHistory) R
  have hr : (usual (together F rainHistory) R).IsRightContinuous := inferInstance
  exact physical_of_extension (mU := ambient R) (R := completedLaw R)
    (F' := usual (together F rainHistory) R) (ρ := Prod.fst) (D := D') (hn:=hn) b d e f p hf

theorem external_difference (hn : 0 < n) (law : Law n P F N c)
    (p : Pred F H) (q : Pred F K)
    (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) (kf : ∀ᵐ ω ∂P, clock 2 0 T K ω ≠ ∞)
    (u : HilbertRead n P N b H T M) (w : HilbertRead n P N b K T J) :
    HilbertRead n P N b (H-K) T (M-J) ∧
    ∀ l : ℝ, 0 < l → ∀ d : ℝ≥0∞,
      P {ω | ENNReal.ofReal l < maximum r T (M-J) ω} ≤
        3200 * (d / ENNReal.ofReal (l^2) + P {ω | d < clock 2 r T (H-K) ω}) := by
  obtain ⟨R,hR,D',_,d,e,f⟩ := external_extension hn law
  letI : @IsProbabilityMeasure (Ω × Cloud) (ambient R) (completedLaw R) :=
    SHEUnified.G20Desc.completed_probability (P := R)
  have hC := usual_complete (together F rainHistory) R
  have hr : (usual (together F rainHistory) R).IsRightContinuous := inferInstance
  exact descent_sub (mU := ambient R) (R := completedLaw R)
    (F' := usual (together F rainHistory) R) (ρ := Prod.fst) (D := D') (hn:=hn) d e f p q hf kf u w

theorem external_limit {X : ℕ → Type*} [mx : ∀ k, MeasurableSpace (X k)]
    {R : ∀ k, Measure (X k)} [∀ k, IsProbabilityMeasure (R k)]
    {L : ∀ k, Filtration ℝ≥0 (mx k)}
    {s : ℕ → ℕ} (hs : ∀ k, 0 < s k) {Z : ∀ k, X k → Measure Point}
    {C : ∀ k, Windows (s k) → X k → ℕ}
    (laws : ∀ k, Law (s k) (R k) (L k) (Z k) (C k))
    {A B : ∀ k, ℝ≥0 → X k → ℝ → E} {I U : ∀ k, ℝ≥0 → X k → E}
    (p : ∀ k, Pred (L k) (A k)) (q : ∀ k, Pred (L k) (B k))
    (f : ∀ k, ∀ᵐ ω ∂R k, clock 2 0 T (A k) ω ≠ ∞)
    (g : ∀ k, ∀ᵐ ω ∂R k, clock 2 0 T (B k) ω ≠ ∞)
    (u : ∀ k, HilbertRead (s k) (R k) (Z k) b (A k) T (I k))
    (w : ∀ k, HilbertRead (s k) (R k) (Z k) b (B k) T (U k))
    (h : ∀ d : ℝ≥0∞, 0 < d →
      Tendsto (fun k => R k {ω | d < clock 2 r T (A k - B k) ω}) atTop (𝓝 0))
    {l : ℝ} (hl : 0 < l) :
    Tendsto (fun k => R k {ω | ENNReal.ofReal l < maximum r T (I k - U k) ω}) atTop (𝓝 0) := by
  exact Noise.risk_limit (L:=ENNReal.ofReal (l^2))
    (R:=fun k d => R k {ω | d < clock 2 r T (A k - B k) ω})
    (ENNReal.ofReal_pos.mpr (pow_pos hl 2)).ne'
    (fun k d => (external_difference (r:=r) (hs k) (laws k) (p k) (q k)
      (f k) (g k) (u k) (w k)).2 l hl d) h

end SHEG14.Selected
