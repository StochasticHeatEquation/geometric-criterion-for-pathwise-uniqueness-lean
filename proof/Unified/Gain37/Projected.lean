import Unified.Gain37.Supply
import Unified.DotTakeover.ManyLogWindowsUpper

/-! The scalar contradiction uses the B106 projection on the very same
physical trials. For the stronger standalone old-center premise no
upper profile needs to occur among the additional finite lists. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor.Many (OldCenterInput)
open DotTakeover.ManyLogProjection (same_pair_sample_upper)
open DotTakeover.JointSampling (physical_common_thresholds relative_error_of_lower)
open G23.Sampling (Within Profile rate)
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ : ℝ} {K : Law} {F : FM → ℝ} {A : Measure ℝ → ℝ}
set_option maxHeartbeats 1400000

theorem projected_upper (d : Data α γ) (wp : PaperWitness.{v} α γ K d.ρ F A) :
    RawUpper d :=
  fun w p hp short => same_pair_sample_upper d w p hp short wp

theorem projected_fixed (d : Data α γ) (wp : PaperWitness.{v} α γ K d.ρ F A)
    (old : OldCenterInput.{0} d (lead d.admissible)) : LogGain.{u} α γ d.C d.G :=
  raw_log d (projected_upper d wp) old

/-- A finite intersection of the physical offset and active interval
thresholds, at a fixed stage of the original counterfamily. -/
theorem cofinal_windows (d : Data α γ) (n : ℕ) (m₀ : ℝ)
    (rich : ∀ δ R : ℝ, 0 < δ → 0 < R → ∃ p : Pair.{0} α γ,
      Within δ R p.coef.ξ p.coef.A ∧ Bad d n m₀ p)
    (ξ M : ℕ → ℝ) (hp : ∀ q, 0 < ξ q ∧ 0 < M q) (I : Finset ℕ) :
    ∀ δ R : ℝ, 0 < δ → 0 < R → ∃ p : Pair.{0} α γ,
      Within δ R p.coef.ξ p.coef.A ∧ Bad d n m₀ p ∧
      ∀ q ∈ I, Laplace30.ShortTransfer.atThreshold p.coef (ξ q) (M q) := by
  induction I using Finset.induction_on with
  | empty =>
    intro δ R hδ hR
    obtain ⟨p,h,b⟩ := rich δ R hδ hR
    exact ⟨p,h,b,by simp⟩
  | @insert q I _ ih =>
    intro δ R hδ hR
    obtain ⟨p,h,b,t⟩ := ih (min δ (ξ q)) (max R (M q)) (lt_min hδ (hp q).1)
      (hR.trans_le (le_max_left _ _))
    refine ⟨p,h.weaken (min_le_left _ _) (le_max_left _ _),b,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨h.2.1.trans (min_le_right _ _),
        (Icc_subset_Icc (neg_le_neg (le_max_right _ _)) (le_max_right _ _)).trans h.2.2⟩
    exact t j hj

/-- Preselect all possible cutoff windows, then apply a single L52
selection to the finite intersections of the B106 thresholds. The
short rates are indexed by the chosen window and may depend on it. -/
theorem all_windows (d : Data α γ) (w : ℕ → Windows)
    (one : ∀ q, VisitPair.FirstWindow.{0} α γ (w q).H (w q).C₂ (w q).first (w q).C₀)
    (extra : ℕ → List Profile.{1}) (fail : ¬ LogGain.{u} α γ d.C d.G) :
    ∃ p : ℕ → Pair.{0} α γ, Sampling d p cap ∧ MaxSmall p ∧
      (∀ i, Small p (extra i)) ∧ ∀ q, RawRate d (w q) p := by
  have no : ¬ LogGain.{0} α γ d.C d.G := fun h => fail (lift_log d.admissible h)
  choose m₀ pos _ rich using counterfamilies d no
  choose C hC e ξ M he he₀ rel hpos grid using fun q =>
    physical_common_thresholds.{0} d.admissible (w q).D.toNNReal (four (w q))
      d.b_pos (w q).R_large m₀ pos
  let bag (n : ℕ) := {p : Pair.{0} α γ // Bad d n (m₀ n) p ∧
    ∀ q ∈ Finset.range (n+1), Laplace30.ShortTransfer.atThreshold p.coef (ξ q n) (M q n)}
  let paths := fun n (a : bag n) => a.val
  have ready : ∀ n δ R, 0 < δ → 0 < R → ∃ a : bag n,
      Within δ R (paths n a).coef.ξ (paths n a).coef.A := by
    intro n δ R hδ hR
    obtain ⟨p,h,b,ok⟩ := cofinal_windows d n (m₀ n) (rich n) (fun q => ξ q n)
      (fun q => M q n) (fun q => hpos q n) (Finset.range (n+1)) δ R hδ hR
    exact ⟨⟨p,b,ok⟩,h⟩
  obtain ⟨a,key,_,_,paid⟩ := VisitPair.FirstSampling.select_first (one 0) (w 0).D_pos
    extra paths pos (fun _ i => i.property.1.2.1) ready
  let p := fun n => paths n (a n)
  have bad (n) : Bad d n (m₀ n) (p n) := (a n).property.1
  have lim : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l₀ : Tendsto level atTop (𝓝 0) := by
    unfold level
    simpa only [zero_div] using lim.div_const (2:ℝ)
  have hp : Sampling d p cap := by
    refine ⟨cap_mono,cap_lim,?_,fun n => (bad n).1,fun n => (bad n).2.2.2,?_,?_⟩
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l₀
        (fun n => (p n).m_pos.le) (fun n => (bad n).2.2.1)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
        (fun n => (p n).coef.pos.le) (fun n => (key n).2.1)
    · intro R
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
        (eventually_ge_atTop R)] with n hn
      have hR : R ≤ (n:ℝ)+1 := by linarith
      exact (Icc_subset_Icc (neg_le_neg hR) hR).trans (key n).2.2
  refine ⟨p,hp,VisitPair.FirstSampling.physical_low_entropy d p cap hp,paid,?_⟩
  intro q
  refine ⟨C q,hC q,e q,he q,he₀ q,relative_error_of_lower pos (he q)
    (fun n => (bad n).2.1) (rel q),grid q (fun n => (p n).coef) ?_⟩
  filter_upwards [eventually_ge_atTop q] with n hn
  exact (a n).property.2 q (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

end Unified.Gain37
