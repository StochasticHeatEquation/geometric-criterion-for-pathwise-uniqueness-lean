import DotLocalizedPartition

/-! Produce an actual probability-space Cut from the short relative
Laplace estimate and the decreasing test correlation estimate. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

def Short (ρ : Measure E) (f : Reader E) (t : ℝ≥0) (g : Test) (K δ : ℝ) : Prop :=
  ∀ x y : State, Along x y →
    lap ρ f t g x - lap ρ f t g y ≤ lap ρ f t g x * (K * amount univ (x,y) + δ)

/-- This is the test-specific correlation statement, with deterministic
upper bound H for the heat expectation of the initial increment. -/
def Assoc (ρ : Measure E) (f : Reader E) (t : ℝ≥0) (p : States) (G : States → ℝ)
    (H : ℝ) : Prop :=
  ∀ W : State → ℝ, Measurable W → (∀ x, W x ∈ Icc (0:ℝ) 1) →
    (∀ x y, Along x y → W y ≤ W x) →
    Integrable (fun w => W (states f p t w).1 * G (states f p t w)) ρ ∧
    (∫ w, W (states f p t w).1 * G (states f p t w) ∂ρ) ≤
      H * (∫ w, W (states f p t w).1 ∂ρ)

omit [IsProbabilityMeasure ρ] in
theorem Assoc.mono {t : ℝ≥0} {p : States} {G : States → ℝ} {H H' : ℝ}
    (h : Assoc ρ f t p G H) (h' : H ≤ H') : Assoc ρ f t p G H' := by
  intro W hw hb hr
  obtain ⟨hi,he⟩ := h W hw hb hr
  exact ⟨hi, he.trans (mul_le_mul_of_nonneg_right h' (integral_nonneg fun _ => (hb _).1))⟩

def Flow.node (h : Flow ρ f) (s : ℝ≥0) (g v : Test) {A : Set ℝ}
    (x : Located A) : Node where
  F := lap ρ f s g x.p.1
  z := amount univ x.p
  D := valAt ρ f s (payment g v) x.p
  hF := (h.lap_bounds s g x.p.1).1
  hz := amount_nn x.ord univ

theorem Flow.charge (h : Flow ρ f) {g v : Test} (inc : Subtest g v)
    {A : Set ℝ} (ha : MeasurableSet A) {t : ℝ≥0} {K δ : ℝ}
    (hs : Short ρ f t g K δ) {p : States} (ord : Along p.1 p.2) :
    valAt ρ f t (payment g v) p ≤
      K * (lap ρ f t g p.1 * amount Aᶜ p) + δ * lap ρ f t g p.1 +
        (h.node t g v (child ha p)).D ∧
    (h.node t g v (child ha p)).F ≤ lap ρ f t g p.1 ∧
    (h.node t g v (child ha p)).F * (h.node t g v (child ha p)).z ≤
      lap ρ f t g p.1 * amount univ p := by
  have hl := middle_lower ha ord
  have hu := middle_upper ha ord
  have rev := h.lap_rev t g hl
  have he := hs _ _ hl
  rw [middle_mass p ha] at he
  have hp : (h.node t g v (child ha p)).D =
      valAt ρ f t (payment g v) (middle A p,p.2) := by
    simp only [Flow.node,child_of ha ord]
  have hf : (h.node t g v (child ha p)).F = lap ρ f t g (middle A p) := by
    simp only [Flow.node,child_of ha ord]
  have hz : (h.node t g v (child ha p)).z ≤ amount univ p := by
    simp only [Flow.node,child_of ha ord,amount]
    exact sub_le_sub_left (real_le hl univ) _
  refine ⟨?_,hf.trans_le rev,mul_le_mul (hf.trans_le rev) hz
    (h.node t g v (child ha p)).hz (h.lap_bounds t g p.1).1⟩
  rw [hp]
  have hh : valAt ρ f t (payment g v) p ≤
      lap ρ f t g p.1 - lap ρ f t g (middle A p) +
        valAt ρ f t (payment g v) (middle A p,p.2) := h.remote inc hl hu t
  linarith only [he,hh]

def Flow.buildCut (h : Flow ρ f) {g v : Test} (inc : Subtest g v)
    {A B : Set ℝ} (hb : MeasurableSet B) (x : Located A)
    {s r t : ℝ≥0} (time : s=r+t)
    {K q δ c : ℝ} (hk : 0 ≤ K) (rate : K*q ≤ c)
    (hs : Short ρ f t g K δ)
    (hfar : Assoc ρ f r x.p (amount Bᶜ) (q * amount univ x.p))
    (hall : Assoc ρ f r x.p (amount univ) (amount univ x.p)) :
    Cut (h.node s g v x) (fun y : Located B => h.node t g v y) δ c := by
  subst s
  let W := lap ρ f t g
  have mw := h.lap_meas t g
  have bw := h.lap_bounds t g
  have rw0 : ∀ a b, Along a b → W b ≤ W a := fun _ _ => h.lap_rev t g
  obtain ⟨i1,e1⟩ := hfar W mw bw rw0
  obtain ⟨i2,e2⟩ := hall W mw bw rw0
  have sem : (∫ w, W (states f x.p r w).1 ∂ρ) = (h.node (r+t) g v x).F :=
    (h.lap_split r t g x.p).symm
  rw [sem] at e1 e2
  refine {
    Ω := E
    P := ρ
    nextNode := fun w => child hb (states f x.p r w)
    Q := fun w => W (states f x.p r w).1
    far := fun w => W (states f x.p r w).1 * amount Bᶜ (states f x.p r w)
    near := fun w => W (states f x.p r w).1 * amount univ (states f x.p r w)
    cost := fun w => valAt ρ f t (payment g v) (states f x.p r w)
    K := K
    q := q
    hK := hk
    rate := rate
    iQ := (conditional h t (lower g)).int ((states_meas h.meas x.p r).fst.prodMk
      (states_meas h.meas x.p r).fst)
    iFar := i1
    iNear := i2
    iCost := (conditional h t (payment g v)).int (states_meas h.meas x.p r)
    restart := h.split r t (payment g v) x.p
    semigroup := sem
    tail := ?_
    total := ?_
    compare := ?_ }
  · simpa only [Flow.node,mul_assoc,mul_comm,mul_left_comm] using e1
  · simpa only [Flow.node,mul_comm] using e2
  · filter_upwards [h.ordered x.p.1 x.p.2 x.ord] with w hw
    exact h.charge inc hb hs (p:=states f x.p r w) (hw r)

end DotIntegrals.Localized
end
