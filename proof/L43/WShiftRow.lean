import L43.WShiftRead

/-! Move every Hilbert row of the genuine Walsh convolution after removing
the past. The deterministic source enters only through its row identity. -/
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


theorem white_row (hy : WhiteFree W (l+h) c v Y E)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F (l+h) v) (x : Space) :
    ∀ᵐ ω ∂P, ⟪outside45 l x,walsh45 W (l+h) c v ω⟫ +
        E l (restartTest (l+h) l (move (-(l:ℝ)) x)) ω =
      ⟪x,Conv.init h (Y l ω)⟫ +
        ⟪x,walsh45 (Shift.white W l) h (later l c) (later l v) ω⟫ := by
  let y := move (-(l:ℝ)) x
  let φ := restartTest (l+h) l y
  have p : PredictableField (restart F l) (later l c) :=
    Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) pc
  obtain ⟨J,hJ,eJ⟩ := walsh_read45 W (outside45 l x) pc hL hc hv
  obtain ⟨K,hK,h0⟩ := white_segment45 hJ l
  obtain ⟨I,hI,eI⟩ := walsh_read45 (Shift.white W l) x p hL
    (fun s => hc (l+s)) (field_at_cut45 (l := l) (h := h) le_rfl hv)
  rw [← shift_row45] at hI
  have hφ : BTest φ := restart_test_bound (l+h) l y
  obtain ⟨M,hM,eM⟩ := hy l le_self_add φ hφ
  have e : ∀ q ω z, integrand45 l c v (heatTest l φ) q ω z =
      if q ∈ Ioc 0 l then integrand45 (l+h) c v (row45 (l+h) (outside45 l x)) q ω z
      else 0 := by
    intro q ω z
    by_cases hq : q ∈ Ioc 0 l
    · have hq' : q ∈ Ioc 0 (l+h) := ⟨hq.1,hq.2.trans le_self_add⟩
      simp only [integrand45,ite_eq_left hq,ite_eq_left hq',row45,outside45,
        restart_test_value _ _ _ hq.2]
      rfl
    simp [integrand45,hq]
  have e' : ∀ q ω z, segment45 l (l+h) c v (row45 (l+h) (outside45 l x)) q ω z =
      if q ∈ Ioc l (l+h) then integrand45 (l+h) c v (row45 (l+h) (outside45 l x)) q ω z
      else 0 := by
    intro q ω z
    by_cases hq : q ∈ Ioc l (l+h)
    · have hq' : q ∈ Ioc 0 (l+h) := ⟨lt_of_le_of_lt bot_le hq.1,hq.2⟩
      simp [integrand45,segment45,hq,hq']
    simp [segment45,hq]
  have hz : J 0 =ᵐ[P] 0 := by
    obtain ⟨p',b,rfl⟩ := hJ
    exact ae_of_all _ fun ω => by simp [(localIntegral_spec W p' b).2.1]
  filter_upwards [eJ,eI,eM,hz,h0,white_local45 W (show 0 ≤ l from bot_le) hJ hM e,
    white_local45 W le_self_add hJ hK e',white_relative45 hK hI] with ω hj hi hm hn hk h1 h2 h3
  change (∫ z, restartTest (l+h) l (move (-(l:ℝ)) x) z ∂(Y l ω).toMeasure) =
      E l (restartTest (l+h) l (move (-(l:ℝ)) x)) ω + M l ω at hm
  rw [row_start45,h1,hn,Pi.zero_apply] at hm
  rw [hj,hi,h3 h,h2,hk,Pi.zero_apply,hm]
  ring

theorem white_move (hy : WhiteFree W (l+h) c v Y E)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F (l+h) v)
    {O R Q : Ω → Space}
    (ho : ∀ x : Space, ∀ᵐ ω ∂P, ⟪x-past l x,O ω⟫ =
      E l (restartTest (l+h) l x) ω + ⟪x,R ω⟫)
    (hm : ∀ᵐ ω ∂P, move l (measureOutput (l+h) l (Y l ω) + R ω) = Q ω) :
    ∀ᵐ ω ∂P, move l (O ω + walsh45 W (l+h) c v ω -
      past l (O ω + walsh45 W (l+h) c v ω)) =
      Q ω + walsh45 (Shift.white W l) h (later l c) (later l v) ω := by
  have he (x : Space) : ∀ᵐ ω ∂P, ⟪outside45 l x,O ω + walsh45 W (l+h) c v ω⟫ =
      ⟪x,Q ω + walsh45 (Shift.white W l) h (later l c) (later l v) ω⟫ := by
    filter_upwards [white_row hy pc hL hc hv x,ho (move (-(l:ℝ)) x),hm] with ω he ho' hm'
    have em := move_measure l 0 h (Y l ω)
    rw [add_zero] at em
    change move l (measureOutput (l+h) l (Y l ω)) = Conv.init h (Y l ω) at em
    rw [map_add,em] at hm'
    rw [inner_add_right,inner_add_right,← hm',inner_add_right,← move_inner]
    change ⟪outside45 l x,O ω⟫ = _ at ho'
    rw [ho']
    linarith only [he]
  filter_upwards [ae_all_iff.mpr (fun i => he (Conv.basis i))] with ω hw
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← move_inner,
    inner_sub_right,← past_inner,← inner_sub_left]
  exact hw i

end Unified.Theory11.Restart43
#print axioms Unified.Theory11.Restart43.white_move
