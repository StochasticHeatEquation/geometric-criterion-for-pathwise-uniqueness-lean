import Unified.VisitPair.FirstWindow46
import Unified.VisitPair.SamplingInterfaceV8

/-! The original sampling choice in physical variables. One lower mass
cutoff controls every normalized first observation in a finite prefix.
The other prescribed lists keep the same coefficient and mass. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)
open G23.Sampling
open ManyLog (unitTime unitTime_pos)
universe w j
set_option maxHeartbeats 1200000
variable {α γ H C₂ c C D : ℝ}

def firstProfile (win : FirstWindow.{w} α γ H C₂ c C) (hD : 0 < D)
    (i : ℕ) : Profile.{w+1} :=
  FirstWindow.requestOne.{w,w+1} win (powerIndex α γ) (unitTime D i) 2 1
    (unitTime_pos hD i) (by norm_num) zero_lt_one

/-- A member of a finite list controls *all* ordinary pairs and all
allowed centers, with the same error and no positive local mass cutoff. -/
theorem read_first_profile (win : FirstWindow.{w} α γ H C₂ c C) (hD : 0 < D)
    (p : ManyLog.Pair.{w} α γ) {i : ℕ} {L : List Profile.{w+1}}
    (mem : firstProfile win hD i ∈ L) {ε : ℝ} (he : 0 ≤ ε)
    (small : Uniform L p.coef.ξ p.coef.A p.m ε) :
    FirstAt.{w} p.coef γ (unitTime D i) H C₂ c C (ε*p.m) := by
  apply (first_at_iff_request.{w,w+1} win (unitTime_pos hD i) p.coef
    (mul_nonneg he p.m_pos.le)).mpr
  exact fun θ y h => small _ mem θ y h.1 h.2

/-- Pre-existing lists are retained at every step. Index 0 is paper
index 1 in the diagonal, so rate n is 1/(n+1). -/
def prefix46 (win : FirstWindow.{w} α γ H C₂ c C) (hD : 0 < D)
    (extra : ℕ → List Profile.{w+1}) (n : ℕ) : List Profile.{w+1} :=
  (List.range (n+1)).flatMap fun i => firstProfile win hD i :: extra i

theorem first_member (win : FirstWindow.{w} α γ H C₂ c C) (hD : 0 < D)
    (extra : ℕ → List Profile.{w+1}) {i n : ℕ} (hi : i ≤ n) :
    firstProfile win hD i ∈ prefix46 win hD extra n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_cons_self⟩

theorem other_member (win : FirstWindow.{w} α γ H C₂ c C) (hD : 0 < D)
    (extra : ℕ → List Profile.{w+1}) {i n : ℕ} (hi : i ≤ n) {q : Profile.{w+1}}
    (hq : q ∈ extra i) : q ∈ prefix46 win hD extra n :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_cons_of_mem _ hq⟩

/-- Uniform finite-grid thresholds *before* any choice of physical pair.
For fixed n the one bound rate n times the original m works at every
i ≤ n, whatever the ordinary increment z. -/
theorem finite_first_thresholds (win : FirstWindow.{w} α γ H C₂ c C)
    (hD : 0 < D) (extra : ℕ → List Profile.{w+1}) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ δ ≤ rate n ∧ (n:ℝ)+1 ≤ R ∧
      ∀ p : ManyLog.Pair.{w} α γ, Within δ R p.coef.ξ p.coef.A → d ≤ p.m →
        (∀ i ≤ n, FirstAt.{w} p.coef γ (unitTime D i) H C₂ c C (rate n*p.m)) ∧
        (∀ i ≤ n, Uniform (extra i) p.coef.ξ p.coef.A p.m (rate n)) := by
  have he : 0 < rate n := by unfold rate; positivity
  obtain ⟨δ,R,hδ,hR,good⟩ := finite_grid_error (prefix46 win hD extra n) hd he
  refine ⟨min δ (rate n),max R ((n:ℝ)+1),lt_min hδ he,
    hR.trans_le (le_max_left _ _),min_le_right _ _,le_max_right _ _,?_⟩
  intro p hw hm
  have h := good _ _ _ (hw.weaken (min_le_left _ _) (le_max_left _ _)) hm
  refine ⟨fun i hi => read_first_profile win hD p (first_member win hD extra hi) he.le h,?_⟩
  intro i hi q hq
  exact h q (other_member win hD extra hi hq)

/-- All fixed grids share the same nonnegative error sequence. -/
theorem rate_of_prefix (p : ℕ → ManyLog.Pair.{w} α γ)
    (bound : ∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (unitTime D i)
      H C₂ c C (rate n*(p n).m)) :
    ∀ i, FirstRate p (unitTime D i) H C₂ c C := by
  intro i
  refine ⟨fun n => rate n*(p n).m,
    fun n => mul_nonneg (by unfold rate; positivity) (p n).m_pos.le,?_,?_⟩
  · have lim : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact lim.congr' (Eventually.of_forall fun n => (mul_div_cancel_right₀ _
      (p n).m_pos.ne').symm)
  · exact (eventually_ge_atTop i).mono fun n hn => bound n i hn

theorem other_small (p : ℕ → ManyLog.Pair.{w} α γ) (extra : ℕ → List Profile.{w+1})
    (bound : ∀ n, ∀ i ≤ n, Uniform (extra i) (p n).coef.ξ (p n).coef.A (p n).m (rate n)) :
    ∀ i, ManyLog.Small p (extra i) := by
  intro i ε he
  have lim : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop i,lim.eventually (gt_mem_nhds he)] with n hn hε
  intro q hq θ y hy ok
  rw [abs_div,abs_of_pos (p n).m_pos]
  exact ((div_le_iff₀ (p n).m_pos).mpr (bound n i hn q hq θ y hy ok)).trans_lt hε

end Unified.VisitPair.FirstSampling
