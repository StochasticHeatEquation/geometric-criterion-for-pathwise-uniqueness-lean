import Unified.DotTakeover.EarlyWindowEntropy
import Unified.DotTakeover.EarlyWindowPsi
import Mathlib.Probability.Kernel.MeasurableIntegral

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.EarlyWindow
open SHEUnified.G20Exact.Entropy (Time)
open Unified.DotTakeover.OrdinaryWindowActual (ordinaryRealAverage real_average_nonneg real_average_le_one)
open G23.JointLaw (Joint IsKernel)
open ClosedWindow (terminal)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard

theorem terminal_barPsi_meas {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [PseudoMetrizableSpace E]
    (Q : FM → ProbabilityMeasure (Joint E)) (hQ : IsKernel Q) {s : ℝ} (hs : 0 < s)
    (k c C : ℝ) (v : ℝ≥0) :
    Measurable (fun μ => ordinaryRealAverage s k c C (terminal v (Q μ))) := by
  let f := fun z : Joint E => barPsi s k c C (z.1.val v)
  have mv : Measurable (fun z : Joint E => z.1.val v) :=
    (measurable_pi_apply v).comp (measurable_subtypeVal.comp measurable_fst)
  have mf : StronglyMeasurable f := ((barPsi_meas hs k c C).comp mv).stronglyMeasurable
  obtain ⟨K,hK,hKQ⟩ := hQ.2
  letI := hK
  have hi := (mf.integral_kernel (κ:=K)).measurable
  convert hi using 1
  funext μ
  rw [hKQ μ,← integral_map mv.aemeasurable (barPsi_meas hs k c C).aestronglyMeasurable]
  exact (barPsi_integral hs k c C (terminal v (Q μ))).symm

theorem clampTime_meas : Measurable clampTime := by
  exact ((measurable_const.max (measurable_const.min measurable_id))).subtype_mk

theorem readTime_meas (h u : ℝ) (N j : ℕ) : Measurable (readTime h u N j) :=
  clampTime_meas.comp (((measurable_id.sub_const h).add_const u).sub_const (scale N j))

/-- The deterministic-start expectation evaluated at the actual state; at the
last (zero) scale the observable itself. -/
def readsFrom {Ω : Type*} (Y : Time → Ω → FM) (R : ℕ → FM → ℝ)
    (h u k c C : ℝ) (N j : ℕ) (t : ℝ) (w : Ω) : ℝ :=
  if j ≤ N then R j (Y (readTime h u N j t) w)
  else barPsi u k c C (Y (readTime h u N (N+1) t) w)

/-- Exact deterministic continuation identity for the ordinary-law averaged
window. This is the Borel reader and independent future-noise instance of
strong-regularization, not a conditional upper-bound hypothesis. -/
def RestartReadIdentity {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (Y : Time → Ω → FM) (R : ℕ → FM → ℝ)
    (h u k c C : ℝ) (N : ℕ) : Prop :=
  ∀ j ≤ N, ∀ t ∈ sampleTimes,
    (fun w => R j (Y (readTime h u N j t) w)) =ᵐ[P]
      P[(fun w => barPsi u k c C (Y (readTime h u N (N+1) t) w)) | F (readTime h u N j t)]

/-- Assemble all conditional reads and their tower relation from deterministic
start expectations and exact restart (including the zero endpoint). -/
theorem reads_from_restart {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {F : Filtration Time m}
    {Y : Time → Ω → FM} (ad : Adapted F Y)
    (mY : Measurable (Function.uncurry Y)) (R : ℕ → FM → ℝ)
    {h u k c C σ Cσ : ℝ} (hu : 0 < u) (hCσ : 1 ≤ Cσ) (N : ℕ)
    (mR : ∀ j ≤ N, Measurable (R j))
    (bR : ∀ j ≤ N, ∀ μ, 0 ≤ R j μ ∧ R j μ ≤ Cσ*(u/dyad j)^σ)
    (restart : RestartReadIdentity P F Y R h u k c C N) :
    Reads P Q F (readsFrom Y R h u k c C N) h u σ Cσ N := by
  let A := readsFrom Y R h u k c C N
  have meas (j : ℕ) (hj : j ≤ N+1) (t : ℝ) :
      Measurable[F (readTime h u N j t)] (A j t) := by
    by_cases hj0 : j ≤ N
    · change Measurable[F (readTime h u N j t)] (fun w => readsFrom Y R h u k c C N j t w)
      simp only [readsFrom,if_pos hj0]
      exact (mR j hj0).comp (ad _)
    · have he : j = N+1 := by omega
      subst j
      change Measurable[F (readTime h u N (N+1) t)] (fun w => readsFrom Y R h u k c C N (N+1) t w)
      simp only [readsFrom,if_neg (Nat.not_succ_le_self N)]
      exact (barPsi_meas hu k c C).comp (ad (readTime h u N (N+1) t))
  have bound (j : ℕ) (hj : j ≤ N+1) (t : ℝ) (w : Ω) :
      0 ≤ A j t w ∧ A j t w ≤ cap Cσ u σ N j := by
    by_cases h : j ≤ N
    · simp only [A,readsFrom,cap,if_pos h]
      exact bR j h _
    · simp only [A,readsFrom,cap,if_neg h]
      exact ⟨barPsi_nonneg _ _ _ _ _,barPsi_le_one _ _ _ _ _⟩
  have allVersion (j : ℕ) (hj : j ≤ N+1) (t : ℝ) (ht : t ∈ sampleTimes) :
      A j t =ᵐ[P] P[A (N+1) t | F (readTime h u N j t)] := by
    by_cases hj0 : j ≤ N
    · change (fun w => readsFrom Y R h u k c C N j t w) =ᵐ[P]
        P[(fun w => readsFrom Y R h u k c C N (N+1) t w) | F (readTime h u N j t)]
      simpa only [readsFrom,if_pos hj0,if_neg (Nat.not_succ_le_self N)] using restart j hj0 t ht
    · have he : j = N+1 := by omega
      subst j
      have hi : Integrable (A (N+1) t) P := (integrable_const (1:ℝ)).mono'
        (((meas _ le_rfl t).mono (F.le _) le_rfl).aestronglyMeasurable)
        (ae_of_all _ fun w => by
          have h := bound _ le_rfl t w
          rw [Real.norm_of_nonneg h.1]
          simpa only [cap,if_neg (Nat.not_succ_le_self N)] using h.2)
      rw [condExp_of_stronglyMeasurable (F.le _) (meas _ le_rfl t).stronglyMeasurable hi]
  refine ⟨fun j hj t _ => meas j hj t,fun j hj t _ => ae_of_all _ (bound j hj t),?_,?_⟩
  · intro j hj t ht
    have hσ : readTime h u N j t ≤ readTime h u N (j+1) t := by
      change (clampTime (t-h+u-scale N j)).val ≤ (clampTime (t-h+u-scale N (j+1))).val
      exact clamp_mono (by linarith [(scale_next_lt hj).le])
    exact (allVersion j (Nat.le_succ_of_le hj) t ht).trans
      ((condExp_condExp_of_le (F.mono hσ) (F.le _)).symm.trans
        (condExp_congr_ae (allVersion (j+1) (Nat.succ_le_succ hj) t ht).symm))
  · intro j hj
    have mA : Measurable (fun p : ℝ × Ω => A j p.1 p.2) := by
      by_cases h : j ≤ N
      · simp only [A,readsFrom,if_pos h]
        exact (mR j h).comp (mY.comp (((readTime_meas _ _ _ _).comp measurable_fst).prodMk measurable_snd))
      · simp only [A,readsFrom,if_neg h]
        exact (barPsi_meas hu k c C).comp (mY.comp (((readTime_meas _ _ _ _).comp measurable_fst).prodMk measurable_snd))
    exact mA.stronglyMeasurable.integral_prod_right'.measurable

end Unified.DotTakeover.EarlyWindow
#print axioms Unified.DotTakeover.EarlyWindow.terminal_barPsi_meas
#print axioms Unified.DotTakeover.EarlyWindow.reads_from_restart
