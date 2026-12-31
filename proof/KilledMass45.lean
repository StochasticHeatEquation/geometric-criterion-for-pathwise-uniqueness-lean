import KilledClock45
import SHEUnified.R2.StablePair

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener)
open Unified.Stable (Index MarkedPRM Compensated)
open RegularizedBounds (mass mass_adapted)
open SHEUnified.R2 (StableEvolution openInterval)
set_option maxHeartbeats 800000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F} {W : WhiteNoise P F}
    {T t s : ℝ≥0} {U : Set ℝ} {V : Window}
    {ξ : Ω → FiniteMeasure ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ}
    {X : ℝ≥0 → Ω → FiniteMeasure ℝ} {f : ℝ≥0 × ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ}

def pair45 (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (s : ℝ≥0) (ω : Ω) := massRead f s (X s ω)

def plus45 (ξ : Ω → FiniteMeasure ℝ) (f : ℝ≥0 × ℝ → ℝ)
    (J : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) := startRead ξ f ω + J s ω

def stoppedMass45 (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (T s : ℝ≥0) := mass X (min s T)

theorem mass_eq45 (μ : FiniteMeasure ℝ) : (∫ _ : ℝ, (1:ℝ) ∂μ.toMeasure) = (μ.mass : ℝ) := by
  rw [integral_const,smul_eq_mul,mul_one]
  rfl

theorem pair_bounds45 (hf : ∀ p, 0 ≤ f p) (hb : ∀ p, ‖f p‖ ≤ 1)
    (s : ℝ≥0) (μ : FiniteMeasure ℝ) :
    0 ≤ massRead f s μ ∧ massRead f s μ ≤ (μ.mass : ℝ) := by
  have hn : 0 ≤ massRead f s μ := integral_nonneg (fun y => hf (s,y))
  have h := norm_integral_le_of_norm_le_const (μ := μ.toMeasure)
    (f := fun y => f (s,y)) (C := 1) (ae_of_all _ fun y => hb (s,y))
  rw [one_mul] at h
  refine ⟨hn,?_⟩
  rw [← Real.norm_of_nonneg hn]
  exact h

structure Terminal45 (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (ξ : Ω → FiniteMeasure ℝ) (X : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (t : ℝ≥0) (f : ℝ≥0 × ℝ → ℝ) (J : ℝ≥0 → Ω → ℝ) : Prop where
  mart : Martingale (plus45 ξ f J) F P
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun r => plus45 ξ f J r ω)
  version : ∀ s ≤ t, plus45 ξ f J s =ᵐ[P] pair45 X f s
  terminal : plus45 ξ f J t =ᵐ[P] mass X t
  earlier : ∀ s ≤ t, ∀ᵐ ω ∂P, 0 ≤ plus45 ξ f J s ω ∧ plus45 ξ f J s ω ≤ mass X s ω
  mean : P[mass X t | F 0] =ᵐ[P] startRead ξ f
  conditional : ∀ s ≤ t, P[mass X t | F s] =ᵐ[P] pair45 X f s
  bound : ∀ s ≤ t, P[mass X t | F s] ≤ᵐ[P] mass X s

theorem terminal45 (hξ : Measurable[F 0] ξ)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hm : Measurable f) (hf : ∀ p, 0 ≤ f p) (hb : ∀ p, ‖f p‖ ≤ 1)
    (hj : Martingale J F P ∧ J 0 =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, IsCadlag (fun r => J r ω))
    (hv : ∀ s ≤ t, pair45 X f s =ᵐ[P] plus45 ξ f J s)
    (he : mass X t =ᵐ[P] plus45 ξ f J t) :
    Terminal45 P F ξ X t f J := by
  have hm0 := start_meas 0 hξ hm
  have hZ : Integrable (startRead ξ f) P := by
    refine hi.mono' (hm0.mono (F.le 0) le_rfl).aestronglyMeasurable ?_
    filter_upwards with ω
    exact (Real.norm_of_nonneg (pair_bounds45 hf hb 0 (ξ ω)).1).le.trans
      (pair_bounds45 hf hb 0 (ξ ω)).2
  have hM : Martingale (plus45 ξ f J) F P :=
    (martingale_const_fun F P hm0.stronglyMeasurable hZ).add hj.1
  have hc (s : ℝ≥0) (hs : s ≤ t) : P[mass X t | F s] =ᵐ[P] plus45 ξ f J s :=
    (condExp_congr_ae he).trans (hM.condExp_ae_eq hs)
  have hprev (s : ℝ≥0) (hs : s ≤ t) :
      ∀ᵐ ω ∂P, 0 ≤ plus45 ξ f J s ω ∧ plus45 ξ f J s ω ≤ mass X s ω := by
    filter_upwards [hv s hs] with ω hw
    rw [← hw]
    exact pair_bounds45 hf hb s (X s ω)
  refine ⟨hM,?_,fun s hs => (hv s hs).symm,he.symm,hprev,?_,
    fun s hs => (hc s hs).trans (hv s hs).symm,?_⟩
  · filter_upwards [hj.2.2] with ω hw
    exact (IsCadlag.const (c := startRead ξ f ω)).add hw
  · filter_upwards [hc 0 bot_le,hj.2.1] with ω h h0
    rw [h,plus45,h0,Pi.zero_apply,add_zero]
  intro s hs
  filter_upwards [hc s hs,hprev s hs] with ω e hw
  exact e.le.trans hw.2

/-- Extend by the terminal mass after T to use Mathlib's unbounded-time
Supermartingale, without assuming a solution or a moment after T. -/
theorem super45 (ha : Adapted F X)
    (g : ∀ t ≤ T, ∃ f J, Terminal45 P F ξ X t f J) :
    Supermartingale (stoppedMass45 X T) F P := by
  have hi (t : ℝ≥0) (ht : t ≤ T) : Integrable (mass X t) P := by
    obtain ⟨_,_,h⟩ := g t ht
    exact (h.mart.integrable t).congr h.terminal
  have had := mass_adapted ha
  refine ⟨fun s => (had (min s T)).mono (F.mono (min_le_left _ _)),?_,
    fun t => hi (min t T) (min_le_right _ _)⟩
  intro s t hst
  by_cases hs : s ≤ T
  · obtain ⟨_,_,h⟩ := g (min t T) (min_le_right _ _)
    unfold stoppedMass45
    rw [min_eq_left hs]
    exact h.bound s (le_min hst hs)
  have hTs := le_of_not_ge hs
  unfold stoppedMass45
  rw [min_eq_right hTs,min_eq_right (hTs.trans hst),
    condExp_of_stronglyMeasurable (F.le s) ((had T).mono (F.mono hTs)) (hi T le_rfl)]

theorem terminal_indicator45 (V : Window) (μ : FiniteMeasure ℝ) (t : ℝ≥0)
    (h : ∀ᵐ x ∂μ.toMeasure, x ∈ V.V) :
    massRead (V.test Wiener t (fun _ => 1)) t μ = (μ.mass : ℝ) := by
  rw [← mass_eq45]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp [test,indicator_of_mem hx]

omit [IsProbabilityMeasure P] in
theorem survival_mean45 (V : Window)
    (g : Terminal45 P F ξ X t (V.test Wiener t (fun _ => 1)) J) :
    P[mass X t | F 0] =ᵐ[P] fun ω =>
      ∫ x, Wiener.real {w : Traj | ∀ r ≤ t, x + w r ∈ V.V} ∂(ξ ω).toMeasure := by
  refine g.mean.trans (ae_of_all _ fun ω => ?_)
  apply integral_congr_ae
  filter_upwards with x
  rw [V.killed_one45 (show 0 ≤ t from bot_le) x,tsub_zero]
  apply congrArg Wiener.real
  ext w
  simp only [V.live_iff,Real.toNNReal_coe,mem_ofPred_eq]

abbrev one45 (V : Window) (t : ℝ≥0) := V.test Wiener t (fun _ => 1)

theorem one_bound45 (V : Window) (t : ℝ≥0) : ∀ p, ‖V.one45 t p‖ ≤ 1 :=
  V.test_bound Wiener t (φ := fun _ => (1:ℝ)) (by intro x; simp)

variable [F.IsComplete P] [F.IsRightContinuous]

theorem Slab45.true_pairing (g : Slab45 D V T U c u ξ X)
    (hc : ∀ s ω y, y ∉ U → c s ω y = 0)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P a.val T c v) (ht : t ≤ T) :
    ∃ J, Compensated D (V.jumpRead45 t U c u (fun _ => 1)) J ∧
      Terminal45 P F ξ X t (V.one45 t) J ∧
      (∀ z : Ω × Stable.Point, z.2.2.1 ∉ V.V → V.jumpRead45 t U c u (fun _ => 1) z = 0) ∧
      P[mass X t | F 0] =ᵐ[P] fun ω =>
        ∫ x, Wiener.real {w : Traj | ∀ r ≤ t, x + w r ∈ V.V} ∂(ξ ω).toMeasure := by
  obtain ⟨J,hj,he,hs⟩ := stationary_jump_pairing g ht
  have hh := jump_true45 hc ht (V.one_bound45 t) ho hr hj
  have ht' : Terminal45 P F ξ X t (V.one45 t) J := by
    refine terminal45 g.known hi (V.test_meas Wiener t measurable_const)
      (V.killed_pos45 t (fun _ => zero_le_one)) (V.one_bound45 t) hh he ?_
    filter_upwards [g.support ht,he t le_rfl] with ω hw h
    exact (V.terminal_indicator45 _ t hw).symm.trans h
  exact ⟨J,hj,ht',hs,V.survival_mean45 ht'⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
/-- Import the original, uncut full equation on the same D and multiplier.
The zero-density presentation is handled separately by stable_density45. -/
theorem original_slab45 {I : ℝ × ℝ} (hξ : Measurable[F 0] ξ)
    (hy : StableEvolution D (some I) T c u ξ .empty X) :
    Slab45 D (openInterval I) T univ c u ξ X := by
  refine ⟨hξ,hy.1,?_⟩
  intro t ht φ hφ B hB
  exact (hy.2.2.2.2.1 t ht).1 φ hφ B hB

theorem original_super45 {I : ℝ × ℝ} (hξ : Measurable[F 0] ξ)
    (hy : StableEvolution D (some I) T c u ξ .empty X)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (ho : Ordered45 P T u v) (hr : Root45 P a.val T c v) :
    Supermartingale (stoppedMass45 X T) F P := by
  have h := original_slab45 hξ hy
  refine super45 h.adapted (ξ := ξ) ?_
  intro t ht
  obtain ⟨J,_,g,_⟩ := h.true_pairing (fun _ _ _ hn => (hn trivial).elim) hi ho hr ht
  exact ⟨_,J,g⟩

end Unified.Theory10.Window
