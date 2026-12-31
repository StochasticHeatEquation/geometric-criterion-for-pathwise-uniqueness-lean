import Unified.Local16.AncestorRawFinalInputs14

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Physical (powerIndex)
open scoped NNReal ENNReal ProbabilityTheory
namespace Unified.Local16.Ancestor14
open Exterior
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

theorem ordinaryShort_error_mono {α γ : ℝ} {b : Fixed α} {J : Set ℝ} {ζ κ e e' : ℝ}
    {T : ℝ≥0} (he : e ≤ e') (hs : OrdinaryShort α γ b J ζ T κ e) :
    OrdinaryShort α γ b J ζ T κ e' := by
  intro Ω m P pr F cp rc d μ ν X Y u v hY hX
  have H := hs (d:=d) μ ν hY hX
  have hn : 0 ≤ ∫ w, payoff J ζ (Y T w) ∂P :=
    integral_nonneg fun w => Real.exp_nonneg _
  exact H.trans (mul_le_mul_of_nonneg_left (show κ*ν.toMeasure.real univ+e ≤ κ*ν.toMeasure.real univ+e' by linarith) hn)

/-- Original ancestors lemma, with its exact explicit relative error
premise at each fixed grid. Coarse, shifted common actual paths,
Wiener exterior cost, weighted high count, physical mass bias and
all finite label accounting have been supplied by actual theorems.

The constant C is the one furnished by the original L30 short estimate
and its uniform threshold guarantee is returned jointly. The explicit
rate hypothesis is exactly e_n=o(m_n) for the original physical
terminal tests (possibly signed e_n); no rate is inferred from plain
absolute convergence. The conclusion is for all sufficiently large N
and then sufficiently large n, uniformly over the actual starting
measures, physical driver, center and terminal time. -/
theorem ancestors_proof {α γ H C₀ B : ℝ} (A : RootAux.Admissible α γ)
    (hH : 32 ≤ H) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B) :
    ∃ C L C₃ c : ℝ, 1 ≤ C ∧ 1 < L ∧ 1 ≤ C₃ ∧ 0 < c ∧
    (∀ (N : ℕ) (I : Finset ℕ) (e : ℝ), 0 < e →
      ∃ ξ R : ℝ, 0 < ξ ∧ 0 < R ∧ ∀ b : Fixed α,
        b.ξ ≤ ξ → Icc (-R) R ⊆ b.A → PhysicalGridBound α γ C b N I e) ∧
    ∀ (b : ℕ → Fixed α) (m : ℕ → ℝ), (∀ n, 0 < m n) → (∀ n, m n ≤ 1) →
      Tendsto (fun n => (b n).ξ) atTop (𝓝 0) →
      (∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Icc (-R) R ⊆ (b n).A) →
      (∀ N : ℕ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n / m n) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, PhysicalGridBound α γ C (b n) N (Finset.Icc 3 N) (e n)) →
      ∀ᶠ N : ℕ in atTop,
      ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧ Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ {Ω : Type} [ms : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
          {F : Filtration ℝ≥0 ms} [F.IsComplete P] [F.IsRightContinuous]
          {d : ClockRoot.Driver P F α} (lo π₀ : FM),
        (∫ x, heatKernel H x ∂lo.toMeasure) ≤ C₀ →
        IsProbabilityMeasure π₀.toMeasure →
        Integrable (fun x : ℝ => x^2) π₀.toMeasure →
        (∫ x, x^2 ∂π₀.toMeasure) ≤ B →
        ∀ {X Y : Paths.Process Ω} {u v : Paths.Field Ω},
        SchemePath d (b n).scheme γ (lo + (m n).toNNReal • π₀) X u →
        SchemePath d (b n).scheme γ lo Y v →
        ∀ t : ℝ≥0, 1 ≤ t → t ≤ 2 → ∀ y : ℝ, |y|≤1 →
        c*(N:ℝ)-E n ≤
          ∑ i ∈ lateExact N, (h i)^(-(powerIndex α γ+1/2)) *
            (let s := t-(h i).toNNReal
             ∫ w in {w | (∫ z, heatKernel (h i) (y-z) ∂(Y s w).toMeasure) ≤ C₃*(h i)^(powerIndex α γ)},
               (((gapState X Y s w : Measure ℝ) (Metric.ball y (L*r i))) /
                ((gapState X Y s w : Measure ℝ) univ)).toReal ∂Bias.law P (ratio X Y (m n)) 2) := by
  classical
  obtain ⟨C,hC,hshort⟩ := physical_short_thresholds A
  obtain ⟨c,hc,hcoarse⟩ := coarse_ancestor_actual A hH hC₀ hB
  have hC' : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨L,C₃,c₀,hL,hC₃,hc₀,Hseq⟩ := ancestors_relative_sequence_exact A hC' hc
  refine ⟨C,L,C₃,c₀,hC,hL,hC₃,hc₀,hshort,?_⟩
  intro b m hm hm' hξ hA hrelative
  filter_upwards [Hseq,eventually_ge_atTop (6:ℕ)] with N hn hN
  obtain ⟨e,helim,herate⟩ := hrelative N
  let ε : ℕ → ℕ → ℝ := fun n _ => |e n|/m n
  have εnn (n i : ℕ) : 0 ≤ ε n i := div_nonneg (abs_nonneg _) (hm n).le
  have εlim (i : ℕ) (_ : i < N-2) : Tendsto (fun n => ε n i) atTop (𝓝 0) := by
    have h := helim.abs
    simpa only [ε,abs_div,abs_of_pos (hm _),abs_zero] using h
  obtain ⟨E,hE,hElim,hAnc⟩ := hn ε εnn εlim
  refine ⟨E,hE,hElim,?_⟩
  let ζ := terminalScale (powerIndex α γ+1/2) N
  have hζ : 0 < ζ := terminalScale_pos _ _
  have hR : 0 < coarseRadius α γ := by unfold coarseRadius; positivity
  filter_upwards [herate,hξ.eventually_lt_const hζ,hA _ hR] with n he hreg hdom
  intro Ω ms P pr F cp rc d lo π₀ hlo hπ hI hMom X Y u v hX hY t ht ht' y hy
  letI := hπ
  let p : FM × FM := (lo,lo+(m n).toNNReal • π₀)
  have hp : p.2 = p.1 + (m n).toNNReal • π₀ := rfl
  have hinit := initial_measure_eq p (m n) π₀ hp
  have hc' := hcoarse N (b n) hreg.le hdom p π₀ hlo hπ hI hMom (m n) (hm n) (hm' n)
    hp hX hY t ht ht' y hy
  have hErr (j : ℕ) (_ : j < N-2) :
      0 ≤ |e n| ∧ |e n| ≤ m n * ε n j := by
    refine ⟨abs_nonneg _,?_⟩
    dsimp [ε]
    have h : |e n| = m n*(|e n|/m n) := by field_simp [(hm n).ne']
    exact h.le
  have hs (j : ℕ) (hj : j < N-2) :
      OrdinaryShort α γ (b n) (Metric.ball y (r N)) ζ (h (j+3)).toNNReal
        (C*(h (j+3))^(-(powerIndex α γ+1/2))) |e n| := by
    have hj' : j+3 ∈ Finset.Icc 3 N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    intro Ω' ms' P' pr' F' cp' rc' d' μ ν X' Y' u' v' hY' hX'
    have hh := he (j+3) hj' y hy (d:=d') μ ν hY' hX'
    have hnonneg : 0 ≤ ∫ w, payoff (Metric.ball y (r N)) ζ (Y' (h (j+3)).toNNReal w) ∂P' :=
      integral_nonneg fun _ => Real.exp_nonneg _
    exact hh.trans (mul_le_mul_of_nonneg_left
      (show C*(h (j+3))^(-(powerIndex α γ+1/2))*ν.toMeasure.real univ+e n ≤
        C*(h (j+3))^(-(powerIndex α γ+1/2))*ν.toMeasure.real univ+|e n| by linarith [le_abs_self (e n)])
      hnonneg)
  have res := hAnc n (d:=d) (b:=b n) (hm n) π₀.toMeasure p hinit hX hY t ht ht' y hy hc'
    (fun _ => |e n|) hErr hs
  simp_rw [physicalAncestorObs_original] at res
  exact res

#print axioms ordinaryShort_error_mono
#print axioms ancestors_proof
end Unified.Local16.Ancestor14
