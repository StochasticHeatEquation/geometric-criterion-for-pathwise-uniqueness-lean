import Unified.Theory10.UniqueField

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}

include hu hb hm in
omit [F.IsComplete P] [F.IsRightContinuous] in
theorem return_event {W : Type*} {X Y : Ω → W}
    (h : X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω := by
  let B := upperBand a T hu hb hm
  have hac : P.restrict (absent D B) ≪ capMeasure D B :=
    Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
  filter_upwards [(ae_restrict_iff' (absent_meas D B)).mp (hac.ae_le h)] with ω he
  exact fun ht => he (no_mark_of_lt D hu hb hm ht)

def scalarRead (B : Ω → ℝ≥0 × ℝ → ℝ → ℝ) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (ω : Ω) (p : ℝ≥0 × ℝ) := B ω p (u p.1 ω p.2)

include hu hb hm hc in
theorem scalar_states (hr : M ≤ R) (hx : Capped D A T U M c u G)
    (hy : Capped D A T U R c v G) (B : Ω → ℝ≥0 × ℝ → ℝ → ℝ)
    (h : testPred F (scalarRead B u)) (hf : testSquare P T U (scalarRead B u))
    (k : testPred F (scalarRead B v)) (kg : testSquare P T U (scalarRead B v))
    {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D (markPart T U (Ioc 0 M) (scalarRead B u)) I)
    (hj : Compensated D (markPart T U (Ioc 0 R) (scalarRead B v)) J)
    {X Y Z : Ω → ℝ}
    (ex : ∀ᵐ ω ∂P, X ω = Z ω + I T ω - tailDrift a T U M (scalarRead B u) ω)
    (ey : ∀ᵐ ω ∂P, Y ω = Z ω + J T ω - tailDrift a T U R (scalarRead B v) ω) :
    X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y ∧
    (∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω) := by
  have he := terminal_agreement D hu hb hm h hf k kg hr hi hj ex ey
    (test_agreement D hu hb hm A hc hr hx hy B)
  exact ⟨he,return_event D hu hb hm he⟩

def stateRead {E : Type*} (B : Ω → ℝ≥0 × ℝ → ℝ → E) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) := B ω (s,y) (u s ω y)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E} {K J : ℝ≥0 → Ω → E}

include hu hb hm hc in
theorem hilbert_states [Countable ι] (hr : M ≤ R) (hx : Capped D A T U M c u G)
    (hy : Capped D A T U R c v G) (B : Ω → ℝ≥0 × ℝ → ℝ → E)
    (h : Pred F (stateRead B u)) (hf : Square P T U (stateRead B u))
    (k : Pred F (stateRead B v)) (kg : Square P T U (stateRead B v))
    (hi : Jump b D (stateRead B u) 0 T (bandSet U (Ioc 0 M)) K)
    (hj : Jump b D (stateRead B v) 0 T (bandSet U (Ioc 0 R)) J)
    {X Y Z : Ω → E}
    (ex : ∀ᵐ ω ∂P, X ω = Z ω + K T ω - vectorDrift a T U M (stateRead B u) ω)
    (ey : ∀ᵐ ω ∂P, Y ω = Z ω + J T ω - vectorDrift a T U R (stateRead B v) ω) :
    X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y ∧
    (∀ᵐ ω ∂P, (T : WithTop ℝ≥0) < firstMark D hu hb hm ω → X ω = Y ω) := by
  have he := hilbert_terminal D hu hb hm b hr h k hf kg hi hj ex ey
    (test_agreement D hu hb hm A hc hr hx hy B)
  exact ⟨he,return_event D hu hb hm he⟩

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem restrict_cap (hx : Capped D A T U M c u G) (hS : S ≤ T) :
    Capped D A S U M c u G :=
  ⟨hx.1,hx.2.1.mono fun _ h => h.mono_measure (box_mono hS _),
    fun r hr => hx.2.2 r (hr.trans hS)⟩

include hu hb hc in
theorem cap_patch {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    (h : ∀ i : ℕ, Capped D A T U (i + 1 : ℝ) c (H i) G) :
    PredictableField F (patch (capTime D hu hb) H) ∧
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ,
      ∀ j, (p.1 : WithTop ℝ≥0) ≤ capTime D hu hb j ω →
        patch (capTime D hu hb) H p.1 ω p.2 = H j p.1 ω p.2) := by
  have he (i j : ℕ) (hij : i ≤ j) (r : ℝ≥0) (_hr : 0 < r) (hrT : r ≤ T) :
      ∀ᵐ ω ∂P[|absent D (upperBand a r hu hb (show 0 < (i:ℝ) + 1 by positivity))],
        ∀ᵐ p ∂timeSpace, p.1 ∈ Ioc 0 r → p.2 ∈ (univ : Set ℝ) →
          H i p.1 ω p.2 = H j p.1 ω p.2 := by
    have hl : (i:ℝ) + 1 ≤ (j:ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have ha := field_agreement D hu hb (by positivity : 0 < (i:ℝ) + 1) A hc hl
      (restrict_cap D A (h i) hrT) (restrict_cap D A (h j) hrT)
    filter_upwards [ha] with ω hw
    filter_upwards [(ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp hw]
      with p hp using fun h1 h2 => hp ⟨h1,h2⟩
  obtain ⟨hp,ha⟩ := conditional_patch D hu hb T univ H (fun i => (h i).1) he
  refine ⟨hp,?_⟩
  filter_upwards [ha] with ω hw
  exact (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
    (hw.mono fun _ he' hh => he' hh.1 hh.2)

end Unified.Theory10
#print axioms Unified.Theory10.scalar_states
#print axioms Unified.Theory10.hilbert_states
#print axioms Unified.Theory10.cap_patch
