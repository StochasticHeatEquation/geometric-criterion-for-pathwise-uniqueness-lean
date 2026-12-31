import L43.Final7

/-! Subtract the past of the actual white stochastic integral.
The deterministic part can include a space-time density or a finite table.
Uses L45's physical scalar shift and the original Walsh integrals. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43
open Unified.DotTakeover Unified.DotTakeover.L44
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

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]


open Unified.Theory11.BandClosure
open FiniteTable
variable {l h : ℝ≥0} {n j : ℕ} {B : Inserts F n} {B' : Inserts F j} {φ : ℝ → ℝ}
    {M : ℝ≥0 → Ω → ℝ} {E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ}


def WhiteFree (W : WhiteNoise P F) (T : ℝ≥0) (c v : ScalarField Ω) (Y : State Ω)
    (E : ℝ≥0 → (ℝ → ℝ) → Ω → ℝ) : Prop :=
  ∀ t ≤ T, ∀ φ : ℝ → ℝ, BTest φ →
    ∃ J, WhiteRead45 W (integrand45 t c v (heatTest t φ)) J ∧
      ∀ᵐ ω ∂P, evaluate (Y t) φ ω = E t φ ω + J t ω

theorem white_reads_table (hy : states W T valid_line45 ν B c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) :
    WhiteFree W T c v Y (fun s => insertStart s (heatTest s) ν B) := by
  intro s hs φ hf
  obtain ⟨J,hj,he⟩ := hy.formulas pc hL hc hv hs hf
  have e : onD (spatialDomain none) v = v := by funext s ω y; simp [onD,spatialDomain]
  rw [e] at hj
  exact ⟨J,hj,he⟩

theorem white_previous (hy : WhiteFree W T c v Y E)
    (hl : l ≤ t) (ht : t ≤ T) (hf : BTest φ)
    (hj : WhiteRead45 W (integrand45 t c v (heatTest t φ)) M) :
    ∀ᵐ ω ∂P, massRead (heatTest t φ) l (Y l ω) =
      E l (fun y => heatTest t φ (l,y)) ω + M l ω := by
  obtain ⟨hm,b,hb⟩ := hf
  let ψ := fun y => heatTest t φ (l,y)
  obtain ⟨hψ,bψ⟩ := free_test_at_cut l t hm hb
  obtain ⟨I,hi,he⟩ := hy l (hl.trans ht) ψ ⟨hψ,b,bψ⟩
  have hz : M 0 =ᵐ[P] 0 := by
    obtain ⟨p,b,rfl⟩ := hj
    exact ae_of_all _ fun ω => by simp [(localIntegral_spec W p b).2.1]
  have e : ∀ q ω y, integrand45 l c v (heatTest l ψ) q ω y =
      if q ∈ Ioc 0 l then integrand45 t c v (heatTest t φ) q ω y else 0 := by
    intro q ω y
    by_cases hq : q ∈ Ioc 0 l
    · have hq' : q ∈ Ioc 0 t := ⟨hq.1,hq.2.trans hl⟩
      simp [integrand45,hq,hq',ψ,free_test_composition hl hm hb hq.2]
    simp [integrand45,hq]
  filter_upwards [he,white_local45 W (show 0 ≤ l from bot_le) hj hi e,hz] with ω hw hi' hz'
  rw [hi',hz',Pi.zero_apply,sub_zero] at hw
  exact hw

theorem white_shift_read (hy : WhiteFree W T c v Y E)
    (ht : l+t ≤ T) (hf : BTest φ)
    (hi : WhiteRead45 (Shift.white W l)
      (integrand45 t (later l c) (later l v) (heatTest t φ)) M)
    {K : Ω → ℝ} (det : E (l+t) φ =ᵐ[P] E l (fun y => heatTest (l+t) φ (l,y)) + K) :
    ∀ᵐ ω ∂P, evaluate (Y (l+t)) φ ω =
      (startRead (Y l) (heatTest t φ) ω + K ω) + M t ω := by
  obtain ⟨J,hj,he⟩ := hy _ ht _ hf
  have prev := white_previous hy (l := l) le_self_add ht hf hj
  obtain ⟨N,hk,h0⟩ := white_segment45 hj l
  rw [← free_shift45] at hi
  have e : ∀ q ω y, segment45 l (l+t) c v (heatTest (l+t) φ) q ω y =
      if q ∈ Ioc l (l+t) then integrand45 (l+t) c v (heatTest (l+t) φ) q ω y else 0 := by
    intro q ω y
    by_cases hq : q ∈ Ioc l (l+t)
    · have hq' : q ∈ Ioc 0 (l+t) := ⟨lt_of_le_of_lt bot_le hq.1,hq.2⟩
      simp [integrand45,segment45,hq,hq']
    simp [segment45,hq]
  have hr (ω) : startRead (Y l) (heatTest t φ) ω =
      massRead (heatTest (l+t) φ) l (Y l ω) := by
    apply integral_congr_ae
    filter_upwards with y
    simpa only [add_zero] using (heat_translate l 0 t y φ).symm
  filter_upwards [he,prev,white_local45 W le_self_add hj hk e,
    white_relative45 hk hi,h0,det] with ω hw hp hd hi' hz he'
  rw [hw,hr,hp,hi' t,hd,hz,Pi.zero_apply,he',Pi.add_apply]
  ring

theorem table_white_states (hy : states W T valid_line45 ν B c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) (ht : l+h ≤ T) :
    states (Shift.white W l) h valid_line45 (Y l) (FiniteTable.window l h B)
      (later l c) (later l v) (later l Y) := by
  constructor
  · intro t
    change Measurable[restart F l t] (Y (l+t))
    rw [restart,Shift.const]
    exact hy.1 _
  intro t h' φ hf
  have pc' : PredictableField (restart F l) (later l c) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) pc
  have hJ := physical (Shift.white W l) valid_line45 h' pc' hL
    (fun s => hc (l+s)) (field_at_cut45 ht hv) hf
  have e : onD (spatialDomain none) (later l v) = later l v := by
    funext s ω y
    simp [onD,spatialDomain]
  rw [e] at hJ
  obtain ⟨hm,b,hb⟩ := hf
  exact white_shift_read (white_reads_table hy pc hL hc hv)
    ((add_le_add_right h' l).trans ht) ⟨hm,b,hb⟩ hJ (closed_ae P l h' ν B φ hm b hb)

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.table_white_states
