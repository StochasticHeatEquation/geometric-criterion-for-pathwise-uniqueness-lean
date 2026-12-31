import CoarseExact.SmoothProfiles

open MeasureTheory ProbabilityTheory Filter Set Topology Real
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse Unified.Clock
open scoped NNReal ENNReal ContDiff Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
open Unified.Laplace30.Coarse.Smooth
set_option maxHeartbeats 2000000

variable {K e R δ A : ℝ} {T : ℝ≥0}

def reversePhi (K e R δ : ℝ) (T : ℝ≥0) (n : ℕ) : Mild.Family :=
  fun t y => W (eps n) K e R ((T:ℝ)+δ-t) y
def reversePsi (K e R δ : ℝ) (T : ℝ≥0) (n : ℕ) : Mild.Family :=
  fun t y => - Ws (eps n) K e R ((T:ℝ)+δ-t) y

theorem reverse_smooth (hd : 0 < δ) (ha : 0 ≤ A) (n : ℕ)
    (hu : ∀ s y, δ ≤ s →
      ‖W (eps n) K e R s y‖ ≤ A ∧ ‖Wy (eps n) K e R s y‖ ≤ A ∧
      ‖Wyy (eps n) K e R s y‖ ≤ A ∧ ‖Ws (eps n) K e R s y‖ ≤ A) :
    WeakTime.Smooth T (reversePhi K e R δ T n) (reversePsi K e R δ T n) A := by
  let b := (T:ℝ)+δ
  let q (p : ℝ×ℝ) := (b-p.1,p.2)
  have hqc : Continuous q := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo q (Mild.strip T) positiveStrip := by
    intro p hp
    have hT : p.1 ≤ (T:ℝ) := hp.1.2
    have hh : 0 < b-p.1 := by dsimp [b]; linarith
    exact ⟨hh,mem_univ _⟩
  have hpos {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) : 0 < b-t := by dsimp [b]; linarith [ht.2]
  have hder {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) :
      deriv (reversePhi K e R δ T n t) = Wy (eps n) K e R (b-t) :=
    funext fun y => (W_spatial (eps_pos n) (hpos ht)).deriv
  have hder2 {t : ℝ} (ht : t ∈ Icc 0 (T:ℝ)) :
      Mild.spaceDeriv (reversePhi K e R δ T n) t = Wyy (eps n) K e R (b-t) := by
    unfold Mild.spaceDeriv
    rw [hder ht]
    exact funext fun y => (W_spatial_two (eps_pos n) (hpos ht)).deriv
  refine ⟨ha,fun t => W_smooth (eps_pos n),?_,?_,?_,?_,?_,?_,?_⟩
  · change Measurable (fun z : ℝ × ℝ => W (eps n) K e R (b-z.1) z.2)
    have hH : Measurable (fun z : ℝ × ℝ => H (eps n) R z.2) :=
      (H_smooth (eps_pos n)).continuous.measurable.comp measurable_snd
    unfold W
    fun_prop
  · change ContinuousOn ((Function.uncurry (W (eps n) K e R)) ∘ q) (Mild.strip T)
    exact (W_cont (eps_pos n)).comp hqc.continuousOn hmaps
  · have hh : ContinuousOn ((Function.uncurry (Wy (eps n) K e R)) ∘ q) (Mild.strip T) :=
      (Wy_cont (eps_pos n)).comp hqc.continuousOn hmaps
    refine hh.congr ?_
    intro p hp
    exact congrFun (hder hp.1) p.2
  · have hh : ContinuousOn ((Function.uncurry (Wyy (eps n) K e R)) ∘ q) (Mild.strip T) :=
      (Wyy_cont (eps_pos n)).comp hqc.continuousOn hmaps
    refine hh.congr ?_
    intro p hp
    exact congrFun (hder2 hp.1) p.2
  · change ContinuousOn (-((Function.uncurry (Ws (eps n) K e R)) ∘ q)) (Mild.strip T)
    have hh : ContinuousOn ((Function.uncurry (Ws (eps n) K e R)) ∘ q) (Mild.strip T) :=
      (Ws_cont (eps_pos n)).comp hqc.continuousOn hmaps
    exact hh.neg
  · intro t ht y
    dsimp only [reversePhi,reversePsi]
    have hh := (W_time (ε:=eps n) (K:=K) (e:=e) (R:=R) (y:=y) (hpos ht)).comp t
      ((hasDerivAt_const t b).sub (hasDerivAt_id' t))
    apply hh.congr_deriv
    ring
  · intro t ht y
    have hδ : δ ≤ b-t := by dsimp [b]; linarith [ht.2]
    obtain ⟨hW,hWy,hWyy,hWs⟩ := hu (b-t) y hδ
    rw [hder ht,hder2 ht]
    exact ⟨by simpa only [reversePhi,Real.norm_eq_abs] using hW,
      by simpa only [Real.norm_eq_abs] using hWy,
      by simpa only [Real.norm_eq_abs] using hWyy,
      by simpa only [reversePsi,abs_neg,Real.norm_eq_abs] using hWs⟩

/-- The actual C-infinity compactly supported approximating family, with the
exact original heat operator, all T≥0 and all positive δ. No spectral or
probabilistic hypothesis enters the construction. -/
theorem regular_profiles_all (T : ℝ≥0) (hk : 0 < K) (he : 0 < e)
    (hR : 0 < R) (hd : 0 < δ) :
    ∃ C, RegularProfiles K e R δ T (smoothF K e R) (smoothQ K e R) C := by
  obtain ⟨C,A,ha,hP,hu⟩ := actual_profiles T hk he hR hd
  refine ⟨C,hP,?_⟩
  intro n
  let b := (T:ℝ)+δ
  have hS := reverse_smooth (K:=K) (e:=e) (R:=R) (T:=T) hd ha n (hu n)
  obtain ⟨L,hL⟩ := hS.regular
  refine ⟨WeakTime.trim n (reversePsi K e R δ T n),L,?_⟩
  dsimp only
  constructor
  · exact hL n
  · intro t ht y
    have hs : 0 < b-t := by dsimp [b]; linarith [ht.2]
    change smoothQ K e R n (b-t) y =
      -(test n y * (-Ws (eps n) K e R (b-t) y) +
        (1/2:ℝ)*deriv (deriv (fun x => test n x * W (eps n) K e R (b-t) x)) y)
    rw [WeakTime.second_mul (test_smooth n).1 (W_smooth (eps_pos n))]
    have hWy : deriv (W (eps n) K e R (b-t)) = Wy (eps n) K e R (b-t) :=
      funext fun x => (W_spatial (eps_pos n) hs).deriv
    rw [hWy,(W_spatial_two (eps_pos n) hs).deriv]
    unfold smoothQ smoothLap
    ring

theorem smooth_input_all (T : ℝ≥0) : SmoothInput T := by
  intro K e R δ hk he hR hd _
  obtain ⟨C,hC⟩ := regular_profiles_all T hk he hR hd
  exact ⟨smoothF K e R,smoothQ K e R,C,hC⟩

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.reverse_smooth
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.regular_profiles_all
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.smooth_input_all
