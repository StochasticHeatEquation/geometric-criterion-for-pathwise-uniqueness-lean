import Unified.DotTakeover.Ancestor.Threshold30

/-! Intersection with an existing selection criterion, and direct use on
the actual ancestor paths at each duration. No choice of pairs is made. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open Unified Unified.Local16 Unified.Local16.Strong
open Unified.Local16.Window05 (massPower)
open Unified.Laplace30 hiding State
open Unified.Laplace30.Coarse Unified.Laplace30.ShortTransfer
open Unified.DotTakeover.Occupation (OriginalRelativeShort)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.AncestorThreshold30
universe u
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {α γ C : ℝ} {m₀ : ℕ → ℝ}

open Unified.AncestorPhysical30
variable {n : ℕ} {B : Fixed α} {e : ℝ}

/-- The caller may intersect any other family of cutoffs pointwise. -/
theorem intersection {ξ R ξ' R' : ℝ} :
    atThreshold B (min ξ ξ') (max R R') ↔
    atThreshold B ξ R ∧ atThreshold B ξ' R' := by
  constructor
  · intro hh
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh.1
    exact ⟨⟨h₁,(Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)).trans hh.2⟩,
      ⟨h₂,(Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)).trans hh.2⟩⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨le_min h₁.1 h₂.1,?_⟩
    rcases le_total R R' with h|h
    · rw [max_eq_right h]
      exact h₂.2
    · rw [max_eq_left h]
      exact h₁.2

/-- Raw integral in the sign convention of Ancestor14.payoff. -/
def integralF {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (J : Set ℝ) (ζ : ℝ) (T : ℝ≥0) :=
  ∫ ω, Real.exp (-(X T ω).toMeasure.real J / ζ) ∂P

theorem integralF_eq {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (X : Paths.Process Ω)
    (J : Set ℝ) (ζ : ℝ) (T : ℝ≥0) :
    integralF P X J ζ T = pathF P X T J ζ := by
  simp only [integralF,pathF,neg_div]

section Driver
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α}

/-- Use the very terminal family supplied by the existing common input. -/
theorem Stage.realized (s : Stage.{u} γ C e n B)
    {Q : ℝ≥0 → Terminal} (hq : Hit27.Realized D B γ Q)
    (N : ℕ) (hN : N ≤ n) (i : ℕ) (hi : i ≤ n) (y : ℝ) (hy : |y| ≤ 1) :
    OriginalRelativeShort (Q (duration i)) (windowTest (J N y) (η α γ N))
      (duration i) (massPower α γ) C e := by
  rw [duration_real]
  exact s N hN i hi _ (realized_terminal hq _) y hy

/-- Evaluate on the physical pair itself, without a separate law premise. -/
theorem Stage.physical (s : Stage.{u} γ C e n B) (ok : RootAux.Admissible α γ)
    (N : ℕ) (hN : N ≤ n) (i : ℕ) (hi : i ≤ n) (y : ℝ) (hy : |y| ≤ 1)
    {μ ν : State} {X Y : Paths.Process Ω} {v w : Paths.Field Ω}
    (hx : SchemePath D B.scheme γ (μ+ν) X v) (hy' : SchemePath D B.scheme γ μ Y w) :
    let U := integralF P Y (J N y) (η α γ N) (duration i)
    let V := integralF P X (J N y) (η α γ N) (duration i)
    0 ≤ U - V ∧ U - V ≤ U * (C * h (i+3)^(-massPower α γ) * ν.toMeasure.real univ + e) := by
  obtain ⟨Q,hQ,law⟩ := terminal_family_B106 D (ofFixed B) ok (duration i)
  have z := s N hN i hi Q hQ y hy μ ν
  have mp : Measurable (payoff (windowTest (J N y) (η α γ N))) :=
    (window_test measurableSet_ball (η_pos _ _ _)).obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted (duration i)).mono (F.le _) le_rfl
  have my := ((scheme_data hy').adapted (duration i)).mono (F.le _) le_rfl
  have mJ : MeasurableSet (J N y) := measurableSet_ball
  unfold delta value at z
  rw [law _ Y w hy',law _ X v hx,integral_map my.aemeasurable mp.aestronglyMeasurable,
    integral_map mx.aemeasurable mp.aestronglyMeasurable,payoff_pathF P Y _ mJ,
    payoff_pathF P X _ mJ,← integralF_eq,← integralF_eq] at z
  exact z
end Driver

/-- Every choice satisfying these thresholds has all fixed grids eventually.
The leading constant is fixed before m₀. -/
theorem cofinal_thresholds (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m₀ : ℕ → ℝ, (∀ n, 0 < m₀ n) →
    ∃ e ξA M_A : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ n, ∀ m : ℝ, m₀ n ≤ m → 0 < e n / m ∧ e n / m ≤ 1 / ((n:ℝ)+1)) ∧
      (∀ m : ℕ → ℝ, (∀ n, m₀ n ≤ m n) → Tendsto (fun n => e n / m n) atTop (𝓝 0)) ∧
      (∀ n, 0 < ξA n ∧ 0 < M_A n) ∧ Tendsto ξA atTop (𝓝 0) ∧ Tendsto M_A atTop atTop ∧
      ∀ n, ∀ B : Fixed α, B.ξ ≤ ξA n → Icc (-(M_A n)) (M_A n) ⊆ B.A →
        Stage.{u} γ C (e n) n B := by
  obtain ⟨C,hC,H⟩ := thresholds.{u} ha hg
  refine ⟨C,hC,?_⟩
  intro m₀ hm
  obtain ⟨ξ,R,hp,h⟩ := H m₀ hm
  let a := fun n : ℕ => min (ξ n) (1/((n:ℝ)+1))
  let r := fun n : ℕ => max (R n) (n:ℝ)
  have pos (n : ℕ) : 0 < a n ∧ 0 < r n :=
    ⟨lt_min (hp n).1 (by positivity),(hp n).2.trans_le (le_max_left _ _)⟩
  obtain ⟨he,hl,_⟩ := smallError_limits hm
  refine ⟨smallError m₀,a,r,he,hl,fun n m hM => error_ratio hm n hM,
    fun m hM => error_tendsto hm hM,pos,?_,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (pos n).1.le)
      (fun n => min_le_right _ _)
  · exact tendsto_atTop_mono (fun n => le_max_right (R n) (n:ℝ)) tendsto_natCast_atTop_atTop
  · intro n B hξ hR
    exact h n B (intersection.mp ⟨hξ,hR⟩).1

theorem fixed_grid_eventually {ξA M_A e : ℕ → ℝ}
    (H : ∀ n, ∀ B : Fixed α, B.ξ ≤ ξA n → Icc (-(M_A n)) (M_A n) ⊆ B.A →
      Stage.{u} γ C (e n) n B)
    {A : ℕ → Fixed α} (hb : ∀ᶠ n in atTop, atThreshold (A n) (ξA n) (M_A n))
    (N : ℕ) :
    ∀ᶠ n in atTop, ∀ i : ℕ, i < N-2 →
    ∀ Q : Terminal, SchemeTerminal.{u} (ofFixed (A n)) γ (duration i) Q →
    ∀ y : ℝ, |y| ≤ 1 →
      OriginalRelativeShort Q (windowTest (J N y) (η α γ N))
        (h (i+3)) (massPower α γ) C (e n) := by
  filter_upwards [hb,eventually_ge_atTop N] with n hn hN
  intro i hi
  exact H n (A n) hn.1 hn.2 N hN i (by omega)

end Unified.AncestorThreshold30
