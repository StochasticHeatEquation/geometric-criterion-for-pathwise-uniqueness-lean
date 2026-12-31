import Unified.Local16.FreeActual
import Unified.Local17.WeakWitness
import Unified.Theory07.ZoomFinalTest
import Unified.Theory10.ZoomThree
import Unified.Theory01.ZoomEnvelope
import Unified.Theory01.ZoomFocusPreimage

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified.Gaussian Unified.Shift
open Unified.Local16.Control Unified.Local17.Physical
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.Theory01

/-- Short spatial control on white solutions. Only the universe needed by
the state kernel is required. In particular the probability is uniform
over all probability spaces and all admissible potentials at this scale. -/
def WhiteShortControl (γ : ℝ) : Prop :=
  ∀ D : ℝ, D = 32 ∨ D = 128 → ∀ M : ℝ, 0 ≤ M →
  ∀ S : Set ℝ, IsCompact S → ∀ K H : ℝ, 0 ≤ K → 0 ≤ H →
  ∀ (n : ℕ) (C : ℝ), 0 ≤ C → ∀ η : ℝ, 0 < η →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, ∃ p : ℝ, 0 < p ∧
      ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {W : WhiteNoise P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
      μ ≠ 0 → pair μ (heatKernel D) ≤ M → Gaussian.Solution W γ μ X u →
      ∀ (A : ℝ → ℝ) (f : Fin n → ℝ → ℝ),
      ContDiff ℝ ∞ A → Function.support A ⊆ S → (∀ x, |A x| ≤ K) →
      (∀ x, |deriv A x| ≤ H) → (∀ x, |deriv (deriv A) x| ≤ H) →
      (∀ i, ContDiff ℝ ∞ (f i)) →
      (∀ i x, |f i x| + |deriv (f i) x| + |deriv (deriv (f i)) x| ≤
        C * heatKernel (D/3) x) →
      p ≤ P.real (success A μ X f D M η δ.toNNReal)

variable {γ L b : ℝ} {n m : ℕ} {ψ : Fin n → ℝ → ℝ}

namespace WhiteZoom

def solutions (γ : ℝ) {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : FM) (X : Paths.Process Ω) : Prop :=
  ∃ (F : Filtration ℝ≥0 mΩ) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
    (W : WhiteNoise P F) (u : Paths.Field Ω), Gaussian.Solution W γ μ X u

theorem one_test (short : WhiteShortControl γ) (hL : 0 < L) :
    OneTestControl (solutions γ) L 8 := by
  intro A f K η hA hf hk hη
  obtain ⟨C,hC,henv⟩ := zoom_envelope hf
  obtain ⟨H,hH,h₁,h₂⟩ := zoom_derivatives hA
  have hK := (abs_nonneg _).trans (hk 0)
  obtain ⟨δ₀,h₀,hs⟩ := short 128 (.inr rfl) L hL.le (tsupport A) hA.2 K H hK hH 1 C hC η hη
  refine ⟨min δ₀ 1,lt_min h₀ one_pos,fun δ hδ => ?_⟩
  obtain ⟨ht,hu⟩ := lt_min_iff.mp hδ.2
  obtain ⟨p,hp,h⟩ := hs δ ⟨hδ.1,ht⟩
  refine ⟨hu,p,hp,?_⟩
  intro Ω mΩ P hP μ X hm sol
  obtain ⟨F,hF,hr,W,u,hy⟩ := sol
  have he := h hy.nonzero hm hy A (fun _ => f) hA.1 subset_closure hk h₁ h₂
    (fun _ => hf.1) (fun _ => henv)
  have hsA : supA A ≤ K :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨x,rfl⟩; exact hk x)
  refine he.trans (measureReal_mono ?_)
  rintro w ⟨ha,hb⟩
  rw [show (128:ℝ)/2 = 64 by norm_num] at hb
  exact ⟨ha 0,hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsA) (by positivity))⟩

theorem box_ne (hL : 0 < L) {μ : FM} (hμ : μ ∈ zoomBox L) : μ ≠ 0 := by
  rintro rfl
  exact (one_div_pos.mpr hL).not_ge (by simpa [pair,FiniteMeasure.toMeasure_zero] using hμ.1)

theorem row (hγ : 1/2 ≤ γ ∧ γ < 1) (hL : 0 < L) (μ : FM) (hμ : μ ∈ zoomBox L)
    (s t : ℝ≥0) : whiteKernel.{0} hγ (s+t) μ =
      (whiteKernel.{0} hγ s μ).bind (whiteKernel.{0} hγ t) := by
  obtain ⟨Ω,mΩ,P,hP,F,hr,hF,W,X,u,sol⟩ := white_exists_zero_universe hγ μ (box_ne hL hμ)
  exact white_chapman (white_start_iff.mp sol).2 s t

theorem free_ne (hn : 0 < n) {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    {M : ℝ} {ξ : FM} (hξ : ξ ∈ freeTarget ψ d M) : ξ ≠ 0 := by
  rintro rfl
  let i : Fin n := ⟨0,hn⟩
  exact (mul_pos (by norm_num : (0:ℝ)<2) (hd i)).not_ge
    (by simpa [pair,FiniteMeasure.toMeasure_zero] using hξ.1 i)

end WhiteZoom

/-- One first duration and bound work for every free duration in [1/2,1].
The factor 1/2 is retained explicitly. -/
theorem white_first_free_window (hγ : 1/2 ≤ γ ∧ γ < 1) (short : WhiteShortControl γ)
    (hL : 0 < L) (hne : (zoomBox L).Nonempty) (hf : ∀ i, Bright (ψ i)) (d : Fin n → ℝ) :
    ∀ᶠ M : ℝ in atTop, 1 ≤ M ∧ 0 < freeCap (8*(1+L)) M ∧
      MeasurableSet (freeTarget ψ d (freeCap (8*(1+L)) M)) ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s ∈ Ioo 0 δ₀, s < 1 ∧
        ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ≥0, (t:ℝ) ∈ Icc (1/2:ℝ) 1 → ∀ ξ ∈ zoomBox L,
          p/2 ≤ (whiteKernel.{0} hγ (s.toNNReal+t) ξ).real
            (freeTarget ψ d (freeCap (8*(1+L)) M)) := by
  let markov : ∀ t, IsMarkovKernel (whiteKernel.{0} hγ t) :=
    atStart.markov (actual_states (white_actual_zero_universe hγ)).1
  obtain ⟨R,_,amp⟩ := amplification_of_short hL hne (WhiteZoom.one_test short hL)
  filter_upwards [eventually_ge_atTop (1:ℝ),gaussian_free_seeds hγ hL hf d R] with M hm free
  have hE := freeTarget_meas hf d (freeCap (8*(1+L)) M)
  obtain ⟨δ₀,h₀,hs⟩ := amp M hm
  refine ⟨hm,free.2.1,hE,δ₀,h₀,fun s hsmall => ?_⟩
  obtain ⟨hlt,p,hp,h⟩ := hs s hsmall
  refine ⟨hlt,p,hp,fun t ht ξ hξ => ?_⟩
  obtain ⟨Ω,mΩ,P,hP,F,hr,hF,W,X,u,sol⟩ :=
    white_exists_zero_universe hγ ξ (WhiteZoom.box_ne hL hξ)
  have hA := amplified_meas R L 8 M
  have ha : p ≤ (whiteKernel.{0} hγ s.toNNReal ξ).real (amplified (seed R) L 8 M) := by
    have hx : Measurable (X s.toNNReal) := (sol.paths.adapted _).mono (F.le _) le_rfl
    rw [← white_from_state (white_start_iff.mp sol).2,measureReal_def,Measure.map_apply hx hA]
    exact h (X := X) hξ ⟨F,hF,hr,W,u,sol⟩
  rw [show p/2 = p*(1/2) by ring]
  exact (Theory10.ZoomTime.bind_real (K := whiteKernel.{0} hγ)
    (WhiteZoom.row hγ hL ξ hξ s.toNNReal t) rfl hA hE hp.le
    (by norm_num : (0:ℝ) ≤ 1/2) ha (free.2.2 t ht)).1

/-- A different tolerance is allowed on each coordinate. This is an
intersection of one-test events with zero potential, even when m = 0. -/
theorem WhiteZoom.target_meas {C : ℝ} (hC : 0 ≤ C) (μ : FM)
    (f : Fin m → ℝ → ℝ) (ε : Fin m → ℝ)
    (hs : ∀ j, ContDiff ℝ ∞ (f j))
    (he : ∀ j x, |f j x| + |deriv (f j) x| + |deriv (deriv (f j)) x| ≤
      C * heatKernel (32/3) x) :
    MeasurableSet {ν : FM | ∀ j, |pair ν (f j) - pair μ (f j)| < ε j} := by
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  simpa [zoomFinalEvent] using zoomFinalEvent_meas (f := fun _ : Fin 1 => f j)
    (fun _ => 0) μ (ε j) hC (fun _ => hs j) (fun _ => he j)

/-- The positive atoms and their probes are fixed before the free mass cap.
For each cap the support and derivative bounds of the logarithm are
uniform in the incoming state. Only pointwise solution witnesses are used. -/
theorem white_final_target_window (hγ : 1/2 ≤ γ ∧ γ < 1) (short : WhiteShortControl γ)
    (hb : 0 < b) (hu : b < 1/16) (μ : FM) (hμ : μ ≠ 0)
    (f : Fin m → ℝ → ℝ) (hf : ∀ j, ZoomPhysical b (f j))
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    let O := {ν : FM | ∀ j, |pair ν (f j) - pair μ (f j)| < ε j}
    MeasurableSet O ∧ ∃ (n : ℕ) (ψ : Fin n → ℝ → ℝ) (d : Fin n → ℝ),
      0 < n ∧ (∀ i, Bright (ψ i)) ∧ (∀ i, 0 < d i) ∧
      ∀ M₂ : ℝ, 0 < M₂ → ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ ∈ Ioo 0 δ₁,
        ∃ q : ℝ, 0 < q ∧ ∀ ξ ∈ freeTarget ψ d M₂,
          q ≤ (whiteKernel.{0} hγ δ.toNNReal ξ).real O := by
  intro O
  obtain ⟨C,hC,hs,he⟩ := zoom_physical_envelope hb hu f hf
  obtain ⟨τ,hτ,_,n,ψ,d,hn,hψ,hrange,hd,_,_,windows⟩ :=
    Theory07.zoom_final_test_error hb hu μ hμ f hf ε hε
  refine ⟨WhiteZoom.target_meas hC μ f ε hs he,n,ψ,d,hn,hψ,hd,fun M₂ hM => ?_⟩
  obtain ⟨R,η,χ,_,hη,hχ,hcut,_,inside⟩ := windows M₂ hM
  obtain ⟨S,K,H,hS,hK,hH,hlog⟩ :=
    zoom_final_log_control hη hχ hcut.range (fun i => (hψ i).test) hrange
  obtain ⟨δ₁,h₁,hshort⟩ := short 32 (.inl rfl) M₂ hM.le S hS K H hK hH m C hC τ hτ
  refine ⟨δ₁,h₁,fun δ hδ => ?_⟩
  obtain ⟨q,hq,control⟩ := hshort δ hδ
  refine ⟨q,hq,fun ξ hξ => ?_⟩
  have hz := WhiteZoom.free_ne hn hd hξ
  obtain ⟨Ω,mΩ,P,hP,F,hr,hF,W,X,u,sol⟩ := white_exists_zero_universe hγ ξ hz
  let A := zoomFinalA η χ ψ d ξ
  obtain ⟨_,_,ha,hsup,hk,h₁',h₂'⟩ := hlog d hd ξ hξ.1
  have hq' := control hz hξ.2 sol A f ha hsup hk h₁' h₂' hs he
  have hE := zoomFinalEvent_meas A ξ τ hC hs he
  have hx : Measurable (X δ.toNNReal) := (sol.paths.adapted _).mono (F.le _) le_rfl
  let markov : ∀ t, IsMarkovKernel (whiteKernel.{0} hγ t) :=
    atStart.markov (actual_states (white_actual_zero_universe hγ)).1
  refine le_trans (b := (whiteKernel.{0} hγ δ.toNNReal ξ).real (zoomFinalEvent A ξ f τ))
    ?_ (measureReal_mono (inside ξ hξ).2)
  rw [← white_from_state (white_start_iff.mp sol).2,measureReal_def,Measure.map_apply hx hE]
  exact hq'.trans (measureReal_mono fun _ hw => hw.1)

/-- Physical form of v8 zoom access. The two applications of Chapman–Kolmogorov
are at the same white kernel and at the same original start in the box. -/
theorem white_physical_window (hγ : 1/2 ≤ γ ∧ γ < 1) (short : WhiteShortControl γ)
    (hb : 0 < b) (hu : b < 1/16) (hL : 0 < L) (hne : (zoomBox L).Nonempty)
    (μ : FM) (hμ : μ ≠ 0) (f : Fin m → ℝ → ℝ) (hf : ∀ j, ZoomPhysical b (f j))
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    ∃ p : ℝ, 0 < p ∧ ∀ ξ ∈ zoomBox L, ENNReal.ofReal p ≤
      whiteKernel.{0} hγ (1-b).toNNReal ξ {ν | ∀ j, |pair ν (f j) - pair μ (f j)| < ε j} := by
  let markov : ∀ t, IsMarkovKernel (whiteKernel.{0} hγ t) :=
    atStart.markov (actual_states (white_actual_zero_universe hγ)).1
  obtain ⟨hO,n,ψ,d,_,hψ,_,last⟩ := white_final_target_window hγ short hb hu μ hμ f hf ε hε
  obtain ⟨M,_,hc,hE,δ₀,h₀,first⟩ := (white_first_free_window hγ short hL hne hψ d).exists
  refine Theory10.ZoomTime.positive (K := whiteKernel.{0} hγ) (box := zoomBox L)
    (start := id) (b := b) ⟨hb,hu⟩ h₀ (WhiteZoom.row hγ hL) hO ?_
  intro s hs
  obtain ⟨_,p,hp,bound⟩ := first s hs
  exact ⟨_,hE,fun t ht => ⟨p/2,half_pos hp,bound t ht⟩,last _ hc⟩

theorem white_access_from_short_control (hγ : 1/2 ≤ γ ∧ γ < 1)
    (short : WhiteShortControl γ) (hb : 0 < b) (hu : b < 1/16) :
    zoomAccess (whiteKernel.{0} hγ) (powerIndex 2 γ) b := by
  apply zoom_access_of_physical _ _ hb
  intro L hL hne μ hμ m f hf δ hδ
  exact white_physical_window hγ short hb hu hL hne μ hμ f hf (fun _ => δ) (fun _ => hδ)

end Unified.Theory01
