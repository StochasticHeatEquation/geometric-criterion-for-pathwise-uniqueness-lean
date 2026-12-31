import MPNodes
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace AnyRank.MP
open Unified Unified.Conv Unified.Theory10 Unified.Group16Stop
open Delayed
set_option maxHeartbeats 600000

open SheTheorem Unified.Couple.Lip
open OrderChain.Rank (H)
open scoped AnyRank.Stability
def readH (h : H) (r : ℝ) :=
  limsup (fun n => Delayed.average h (low n (ix n r)) (δ n)) atTop

theorem readH_eq (h : H) : readH h =ᵐ[volume] ⇑h := by
  have hl := (Lp.memLp h).locallyIntegrable (by norm_num)
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hl] with r hr
  exact (at_point (s:=fun n => low n (ix n r)) hl (hr 0) (small 0) dp (fun n => close n r)).limsup_eq


lemma ix_meas (n : ℕ) : Measurable (ix n) := by
  intro A _
  have he : ix n ⁻¹' A = ⋃ j ∈ A, Ioc (low n j) (high n j) := by
    ext r
    simp only [mem_preimage,mem_iUnion, ← pick]
    simp
  rw [he]
  exact MeasurableSet.biUnion (Set.to_countable _) fun _ _ => measurableSet_Ioc

lemma eval_meas (s : Set ℝ) (ms : MeasurableSet s) (hs : volume s ≠ ⊤) :
    Measurable (fun h : H => ∫ r in s, h r) := by
  let x : H := indicatorConstLp 2 ms hs (1:ℝ)
  have eq : (fun h : H => ∫ r in s, h r) = (innerSL ℝ x : H → ℝ) := by
    exact funext fun h => (L2.inner_indicatorConstLp_one (𝕜:=ℝ) ms hs h).symm
  rw [eq]
  exact (innerSL ℝ x).continuous.measurable

lemma sliceH (n : ℕ) :
    Measurable (fun p : H × ℤ => Delayed.average p.1 (low n p.2) (δ n)) := by
  apply measurable_from_prod_countable_left
  intro j
  exact (eval_meas (Ioc (low n j - δ n) (low n j)) measurableSet_Ioc
    measure_Ioc_lt_top.ne).div (measurable_const (a:=δ n))


lemma varying {X : Type*} [MeasurableSpace X] (f : ℕ → X × ℤ → ℝ)
    (h : ∀ n, Measurable (f n)) :
    Measurable (fun p : X × ℝ => limsup (fun n => f n (p.1, ix n p.2)) atTop) := by
  apply Measurable.limsup
  intro n
  have m : Measurable (fun p : X × ℝ => (p.1, ix n p.2)) :=
    measurable_fst.prodMk ((ix_meas n).comp measurable_snd)
  exact (h n).comp m

theorem readH_meas : Measurable (Function.uncurry readH) :=
  varying (X:=H) (fun n p => Delayed.average p.1 (low n p.2) (δ n)) sliceH

#print axioms readH_eq
#print axioms readH_meas
