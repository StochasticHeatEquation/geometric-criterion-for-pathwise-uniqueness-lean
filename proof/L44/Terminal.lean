import L44.ReadResidual

/-! Prefix comparison and two scalar equalities give the entire
finite comparison. Neither scalar equality asserts positivity. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}

abbrev TestFamily := ℝ≥0 → (ℝ → ℝ) → Test

def funded (ξ : Law Ω) (q : Emission Ω) (S : ℝ≥0) (f : Test) :=
  startRead ξ f + sourceRead S f q

def adjusted (S : ℝ≥0) (U : Set ℝ) (δ M L : ℝ) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (ξ : Law Ω) (q : Emission Ω) (f : Test) (ω : Ω) :=
  funded ξ q S f ω + markRead (D.N ω) S U δ M c u ω f + residual a δ L S c u ω f

/-- Single-solution integrating-factor identity. The mark set is
closed at S, so no zero-atom hypothesis at the terminal time occurs. -/
def DampedRead (K : TestFamily) (T : ℝ≥0) (U : Set ℝ) (δ M L : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (ξ : Law Ω) (q : Emission Ω) : Prop :=
  ∀ S ≤ T, ∀ E ∈ ringSets, ∀ᵐ ω ∂P,
    let f := K S (oneSet E)
    rawRead D S U δ M f c u (funded ξ q S f) ω =
      adjusted D S U δ M L c u ξ q (damped (rate a δ L) S f) ω

include hu hb hc in
theorem adjusted_le {f g : Test} (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (data : PairData F P I T ξ ν q r) (hp : PredictableField F v)
    (hs : Square P T univ v) (hi : ∀ᵐ ω ∂P, Integrable (vecTest v ω) (box T univ))
    (hS : S ≤ T) (h : TestPair f g) (ho : stripOrder P T u v)
    (hm : ∀ᵐ ω ∂P, DepositOrder (D.N ω) (Ioc 0 S ×ˢ U ×ˢ Ioc δ M) c u v ω) :
    ∀ᵐ ω ∂P, PosLe (adjusted D S U δ M L c u ξ q f ω) (adjusted D S U δ M L c v ν r g ω) := by
  have vs : Square P S univ v := hs.mono fun _ e => e.mono_measure (box_mono hS _)
  filter_upwards [inputs_le data hS h,marks_le D hu hb hc hd hp vs h hm,
    residual_le hc a hd hn hp hi h hS ho] with ω h₁ h₂ h₃
  exact (h₁.plus h₂).plus h₃

include hu hb hc in
theorem terminal_order (hd : 0 < δ) (hn : ∀ t ω x, 0 ≤ c t ω x)
    (data : PairData F P I T ξ ν q r) (hp : PredictableField F u)
    (hv : PredictableField F v) (hs : Square P T univ v)
    (hi : ∀ᵐ ω ∂P, Integrable (vecTest v ω) (box T univ))
    (hh : HistoryComparison D T U δ M c u v)
    (hx : DampedRead D ((openInterval I).test Wiener) T U δ M L c u ξ q)
    (hy : DampedRead D heatTest T U δ M L c v ν r) :
    stripOrder P T u v ∧ TestOrder D I T U δ M c u v ξ ν q r := by
  obtain ⟨ho,hm⟩ := history_order D hu hb hd hn hp hv hh
  refine ⟨ho,?_⟩
  intro S hS E hE
  have h := (ring_tests I S hE).with_damp (rate_pos a hd hc.nonneg).le S
  have hz := adjusted_le D hu hb hc hd hn data hv hs hi hS h ho
    (M := M) (hm.mono fun _ e => e.2 S hS)
  filter_upwards [hx S hS E hE,hy S hS E hE,hz] with ω h₁ h₂ h₃
  dsimp only [funded] at h₁ h₂ ⊢
  rw [h₁,h₂]
  exact h₃

end Unified.DotTakeover.L44
#print axioms Unified.DotTakeover.L44.adjusted_le
#print axioms Unified.DotTakeover.L44.terminal_order
