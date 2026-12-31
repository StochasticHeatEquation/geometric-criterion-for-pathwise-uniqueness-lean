import KilledRead45

/-! One physical reading for all the conclusions at a prescribed
terminal time. Early-time path comparisons use the selected versions. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

variable {J : ℝ≥0 → Ω → ℝ}

/-- Conditional remaining loss, not a sample-path cumulative loss. -/
def remaining45 (X : ℝ≥0 → Law Ω) (T : ℝ≥0) (ξ : Law Ω)
    (f : ℝ≥0 × ℝ → ℝ) (J : ℝ≥0 → Ω → ℝ) :=
  regular45 X T - plus45 ξ f J

structure At45 (P : Measure Ω) (F : Filtration ℝ≥0 m) (R : Noise45 Ω)
    (G : Set (ℝ≥0 × ℝ)) (T : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Law Ω) (X : ℝ≥0 → Law Ω) (A : Calendar45) (t : ℝ≥0)
    (J : ℝ≥0 → Ω → ℝ) : Prop where
  physical : R (integrand45 t c u (A.weight t)) J
  support : ∀ s ω y, (s,y) ∉ G → integrand45 t c u (A.weight t) s ω y = 0
  law : Terminal45 P F ξ X t (A.weight t) J
  maximum : Peak45 P (plus45 ξ (A.weight t) J) t
  simultaneous : ∀ᵐ ω ∂P, plus45 ξ (A.weight t) J t ω = regular45 X T t ω ∧
    ∀ s ≤ t, 0 ≤ plus45 ξ (A.weight t) J s ω ∧
      plus45 ξ (A.weight t) J s ω ≤ regular45 X T s ω
  survival : ∀ s ≤ t, plus45 ξ (A.weight t) J s =ᵐ[P]
    fun ω => ∫ x, survive45 G s t x ∂(X s ω).toMeasure
  loss : ∀ s ≤ t, remaining45 X T ξ (A.weight t) J s =ᵐ[P]
    fun ω => ∫ x, exit45 G s t x ∂(X s ω).toMeasure
  lossSuper : Supermartingale (remaining45 X T ξ (A.weight t) J) F P
  lossPath : ∀ᵐ ω ∂P, IsCadlag (fun s => remaining45 X T ξ (A.weight t) J s ω)

omit [IsProbabilityMeasure P] in
theorem Checked45.terminal [F.IsComplete P] (g : Checked45 P F R G r T c u ξ X A)
    (t : ℝ≥0) (ht : t ≤ T) : ∃ J, At45 P F R G T c u ξ X A t J := by
  obtain ⟨J,hJ,hF,hB⟩ := g.regular.simultaneous t ht
  have hp := hF.peak45 (A.weight_meas t) (A.weight_nonneg t) (A.weight_bound t)
    g.equation.known g.integrable (g.finite t ht J hJ)
  refine ⟨J,hJ,g.active ht,hF,hp,hB,?_,?_,
    g.regular.massVersionSuper.sub_martingale hF.mart,?_⟩
  · intro s hs
    refine (hF.version s hs).trans ?_
    filter_upwards [g.supported (hs.trans ht)] with ω hx
    exact (g.schedule.reads hs ht (X s ω) hx).1
  · intro s hs
    filter_upwards [hF.version s hs,g.regular.version s (hs.trans ht),
      g.supported (hs.trans ht)] with ω he hv hx
    rw [remaining45,Pi.sub_apply,Pi.sub_apply,he,← hv]
    exact (g.schedule.reads hs ht (X s ω) hx).2
  exact hF.cadlag.mono fun ω hw => (g.regular.cadlag ω).sub hw

omit [IsProbabilityMeasure P] in
theorem At45.simultaneous_loss (h : At45 P F R G T c u ξ X A t J) :
    ∀ᵐ ω ∂P, remaining45 X T ξ (A.weight t) J t ω = 0 ∧
      ∀ s ≤ t, 0 ≤ remaining45 X T ξ (A.weight t) J s ω ∧
        remaining45 X T ξ (A.weight t) J s ω ≤ regular45 X T s ω ∧
        regular45 X T s ω - regular45 X T t ω =
          remaining45 X T ξ (A.weight t) J s ω - (J t ω - J s ω) := by
  filter_upwards [h.simultaneous] with ω hw
  refine ⟨sub_eq_zero.mpr hw.1.symm,?_⟩
  intro s hs
  refine ⟨sub_nonneg.mpr (hw.2 s hs).2,sub_le_self _ (hw.2 s hs).1,?_⟩
  rw [← hw.1]
  simp only [remaining45,Pi.sub_apply,plus45]
  ring

end Unified.DotTakeover.L44
