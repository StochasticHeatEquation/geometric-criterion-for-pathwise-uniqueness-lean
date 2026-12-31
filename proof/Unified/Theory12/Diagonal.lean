import Unified.Theory12.Determining
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem countable_subseq {ι : Type*} [Countable ι]
    {X : ℕ → Ω → ι → ℝ} {Y : Ω → ι → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n ω => X n ω i) atTop (fun ω => Y ω i)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P, ∀ i, Tendsto (fun n => X (r n) ω i)
      atTop (𝓝 (Y ω i)) := by
  cases isEmpty_or_nonempty ι with
  | inl he => exact ⟨id, strictMono_id, ae_of_all _ fun _ i => isEmptyElim i⟩
  | inr he =>
    obtain ⟨e,he'⟩ := exists_surjective_nat ι
    let Z (k n : ℕ) (ω : Ω) (i : Fin (k+1)) := X n ω (e i)
    let W (k : ℕ) (ω : Ω) (i : Fin (k+1)) := Y ω (e i)
    let A (k n : ℕ) := {ω | 1 / ((k:ℝ)+1) ≤ dist (Z k n ω) (W k ω)}
    have pick (k : ℕ) : ∃ n, k ≤ n ∧ P (A k n) < (2:ℝ≥0∞)⁻¹ ^ k := by
      have hk : TendstoInMeasure P (Z k) atTop (W k) := finite_joint fun i => h (e i)
      have hl := tendstoInMeasure_iff_dist.mp hk (1 / ((k:ℝ)+1)) (by positivity)
      exact ((eventually_ge_atTop k).and (hl.eventually (gt_mem_nhds
        (pos_iff_ne_zero.mpr (pow_ne_zero k (by simp : (2:ℝ≥0∞)⁻¹ ≠ 0)))))).exists
    choose r hr hr' using pick
    have ha : (∑' k, P (A k (r k))) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k => (hr' k).le)
      simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
    obtain ⟨φ,hφ,hm⟩ := strictMono_subseq_of_id_le hr
    refine ⟨r ∘ φ,hm,?_⟩
    filter_upwards [ae_eventually_notMem (s := fun k => A k (r k)) ha] with ω hω
    intro i
    obtain ⟨j,rfl⟩ := he' i
    suffices Tendsto (fun k => X (r k) ω (e j)) atTop (𝓝 (Y ω (e j))) from
      this.comp hφ.tendsto_atTop
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hω, eventually_ge_atTop j] with k hk hj
    have hb : dist (Z k (r k) ω) (W k ω) < 1 / ((k:ℝ)+1) := lt_of_not_ge hk
    exact (dist_pi_le_iff (by positivity) |>.mp hb.le) ⟨j, Nat.lt_succ_of_le hj⟩

theorem joint_weak_subseq {ι : Type*} [Countable ι]
    {M : ℕ → Ω → ι → FiniteMeasure ℝ} {N : Ω → ι → FiniteMeasure ℝ}
    (h : ∀ i j, TendstoInMeasure P (fun n ω => observe (probe j) (M n ω i)) atTop
      (fun ω => observe (probe j) (N ω i))) (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => M (s (r n)) ω) atTop (𝓝 (N ω)) := by
  let X (n : ℕ) (ω : Ω) (j : ι × ℕ × ℕ × ℕ) := observe (probe j.2) (M (s n) ω j.1)
  let Y (ω : Ω) (j : ι × ℕ × ℕ × ℕ) := observe (probe j.2) (N ω j.1)
  obtain ⟨r,hr,ha⟩ := countable_subseq (P := P) (X := X) (Y := Y)
    (fun j ε hε => (h j.1 j.2 ε hε).comp hs.tendsto_atTop)
  exact ⟨r,hr,ha.mono fun _ hω => tendsto_pi_nhds.mpr fun i => probe_weak fun j => hω (i,j)⟩

theorem joint_weak_in_probability [IsFiniteMeasure P] {ι : Type*} [Countable ι]
    {M : ℕ → Ω → ι → FiniteMeasure ℝ} {N : Ω → ι → FiniteMeasure ℝ}
    (h : ∀ i j, TendstoInMeasure P (fun n ω => observe (probe j) (M n ω i)) atTop
      (fun ω => observe (probe j) (N ω i)))
    {E : Type*} [PseudoMetricSpace E] {ψ : (ι → FiniteMeasure ℝ) → E} (hc : Continuous ψ)
    (hm : ∀ n, AEStronglyMeasurable (fun ω => ψ (M n ω)) P) :
    TendstoInMeasure P (fun n ω => ψ (M n ω)) atTop (fun ω => ψ (N ω)) := by
  intro ε hε
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨φ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hs
  obtain ⟨r,_,hr⟩ := joint_weak_subseq h (s ∘ φ) hφ
  refine ⟨φ ∘ r, ?_⟩
  exact tendstoInMeasure_of_tendsto_ae (g := fun ω => ψ (N ω))
    (fun n => hm (s (φ (r n)))) (hr.mono fun _ hw => (hc.tendsto _).comp hw) ε hε

end Unified.Theory12
