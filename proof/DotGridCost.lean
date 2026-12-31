import DotL30Limit

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

open Unified.Local17.Physical (powerIndex)
open Unified.Laplace30 (SchemeTerminal ofFixed readLaw Passage22)
open Unified.Laplace30.Coarse (fullPrice windowPrice reader_lower reader_upper reader_short
  coarseRate coarseRate_pos LocalizedIto RawIto BridgeHalf raw_coarse_lower window_price_eq)
namespace Link30
namespace FixedGrid
universe u
variable {α γ H C₀ : ℝ} {E : Type} [MeasurableSpace E]


variable {d : Data} {ρ : Measure E} {f : Reader E} {S : Set Query}

def cutsFor (p : Tuning d) (t : Query) : ℕ :=
  Classical.choose (depth t p.hr (show 0 < 1/(8*p.A) from
    one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le p.ha))))

theorem first_tail (p : Tuning d) (t : Query) :
    2 * Real.exp (-(p.R^2*2^cutsFor p t)/256) / t.η ≤ 1/(8*p.A) :=
  Classical.choose_spec (depth t p.hr (show 0 < 1/(8*p.A) from
    one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le p.ha))))


/-- A single finite number of cuts, chosen once for the whole family.
For the empty family the sup in the natural numbers is zero. -/
def gridDepth (p : Tuning d) (S : Set Query) : ℕ := by
  classical
  exact if hs : S.Finite then hs.toFinset.sup (cutsFor p) else 0

theorem count_le (p : Tuning d) (hs : S.Finite) {t : Query} (ht : t ∈ S) :
    cutsFor p t ≤ gridDepth p S := by
  classical
  unfold gridDepth
  rw [dif_pos hs]
  exact Finset.le_sup (f:=cutsFor p) (hs.mem_toFinset.mpr ht)

theorem common_tail (p : Tuning d) (hs : S.Finite) {t : Query} (ht : t ∈ S) :
    2 * Real.exp (-(p.R^2*2^gridDepth p S)/256) / t.η ≤ 1/(8*p.A) := by
  have hpow : (2:ℝ)^cutsFor p t ≤ 2^gridDepth p S :=
    pow_le_pow_right₀ (by norm_num) (count_le p hs ht)
  have h := neg_le_neg (mul_le_mul_of_nonneg_left hpow (sq_nonneg p.R))
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 256))) (by norm_num : (0:ℝ) ≤ 2))
    t.pos.le).trans (first_tail p t)

/-- Only the short-time prices occur here. The index set and every
duration are chosen before the regularization and both initial states. -/
def Errors (p : Tuning d) (S : Set Query) (ρ : Measure E) (f : Reader E) : Set ℝ :=
  {δ | 0 ≤ δ ∧ ∀ t ∈ S, ∀ j : ℕ, j < gridDepth p S →
    Short ρ f (remain t (j+1)) (t.full p.R p.ε)
      ((p.grid t).K j) (δ / ((gridDepth p S:ℝ)+1))}

def residual (p : Tuning d) (S : Set Query) (ρ : Measure E) (f : Reader E) : ℝ :=
  sInf (Errors p S ρ f)

theorem residual_nonneg (p : Tuning d) (S : Set Query) (ρ : Measure E) (f : Reader E) :
    0 ≤ residual p S ρ f :=
  Real.sInf_nonneg fun _ h => h.1

theorem residual_le {p : Tuning d} {δ : ℝ} (h : δ ∈ Errors p S ρ f) :
    residual p S ρ f ≤ δ :=
  csInf_le (s:=Errors p S ρ f) ⟨0,fun _ hx => hx.1⟩ h

theorem errors_nonempty [IsProbabilityMeasure ρ] (p : Tuning d) (S : Set Query)
    (flow : Flow ρ f) : (Errors p S ρ f).Nonempty := by
  let M := (gridDepth p S:ℝ)+1
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M,hM.le,?_⟩
  intro t _ j _ x y hxy
  have he : 1 ≤ M / ((gridDepth p S:ℝ)+1) := (one_le_div hM).mpr le_rfl
  have hp := flow.lap_bounds (remain t (j+1)) (t.full p.R p.ε)
  refine (sub_le_self _ (hp y).1).trans (le_mul_of_one_le_right (hp x).1 ?_)
  exact he.trans (le_add_of_nonneg_left (mul_nonneg ((p.grid t).hk j)
    (amount_nn (p:=(x,y)) hxy _)))

variable {I : Type*} {l : Filter I} {P : I → Measure E} [∀ b, IsProbabilityMeasure (P b)]
  {F : I → Reader E}

theorem errors_eventually (p : Tuning d) (hs : S.Finite) (flow : ∀ b, Flow (P b) (F b))
    (short : LocalShort l P F d.K d.a) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ b in l, δ ∈ Errors p S (P b) (F b) := by
  have hp : ∀ᶠ b in l, ∀ t ∈ S, ∀ j ∈ Finset.range (gridDepth p S),
      Short (P b) (F b) (remain t (j+1)) (t.full p.R p.ε)
        ((p.grid t).K j) (δ/((gridDepth p S:ℝ)+1)) := by
    apply (Filter.eventually_all_finite hs).mpr
    intro t _
    apply (eventually_all_finset _).mpr
    intro j _
    have hδ : 0 < δ / ((gridDepth p S:ℝ)+1) := by positivity
    filter_upwards [short t p.R p.ε p.hr p.he _ (remain_pos t (j+1)) _ hδ] with b hb
    exact (flow b).short_mono hb (mul_le_mul_of_nonneg_left (short_scale t j p.N p.hn) d.hk)
  filter_upwards [hp] with b hb
  exact ⟨hd.le,fun t ht j hj => hb t ht j (Finset.mem_range.mpr hj)⟩

theorem residual_limit (p : Tuning d) (hs : S.Finite) (flow : ∀ b, Flow (P b) (F b))
    (short : LocalShort l P F d.K d.a) :
    Tendsto (fun b => residual p S (P b) (F b)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun b =>
    ha.trans_le (residual_nonneg p S (P b) (F b)),?_⟩
  intro a ha
  filter_upwards [errors_eventually p hs flow short (half_pos ha)] with b hb
  exact (residual_le hb).trans_lt (half_lt_self ha)

end FixedGrid

end Link30
end DotIntegrals.Localized
end
