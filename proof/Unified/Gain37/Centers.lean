import Unified.Gain37.Actual
import Unified.DotTakeover.LocalizedAncestor.Canonical
import Unified.VisitPair.FirstCounter46

/-! A countable choice of thresholds is possible before the physical sequence.
Its index may depend on the sequence. Neither the center constants nor the
first large grid need be uniform in (t,y). -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor
open DotTakeover.LocalizedAncestor.Many (oldAt old_eq liftPair sampled_eq_many OldCenterInput)
universe u v
variable {α γ H D : ℝ} {p : ℕ → ManyLog.Pair.{0} α γ}
set_option maxHeartbeats 1200000

/-- Pointwise old-center estimate, including its original order of limits. -/
def AtCenter (p : ℕ → ManyLog.Pair.{0} α γ) (t y : ℝ) : Prop :=
  ∃ L C₃ c : ℝ, 0 < L ∧ 0 < C₃ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    Below (fun _ => c*N) (fun n => oldAt (p n) L C₃ N t y)

def Cutoff (D k : ℝ) (q : ℕ) := threshold D ((q:ℝ)+1) ((q:ℝ)+1) k

theorem cutoff_pos {k : ℝ} (hD : 0 < D) (q : ℕ) : 0 < Cutoff D k q :=
  threshold_pos hD (by positivity) k

theorem included {t y : ℝ} (at₀ : AtCenter p t y) :
    (t,y) ∈ ⋃ j, goodCenters (fun n => liftPair (p n)) j := by
  obtain ⟨L,B,c,_,_,hc,h⟩ := at₀
  obtain ⟨J,hJ⟩ := exists_nat_gt (max L B)
  obtain ⟨K,hK⟩ := exists_nat_one_div_lt hc
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine mem_iUnion.mpr ⟨(J,K,M),mem_iInter.mpr fun N => mem_iInter.mpr fun hN => ?_⟩
  obtain ⟨e,lim,low⟩ := hM N hN
  refine lower_of_error lim ?_
  filter_upwards [low] with n hn
  have leL : L ≤ (J:ℝ)+1 := by linarith [le_max_left L B]
  have leB : B ≤ (J:ℝ)+1 := by linarith [le_max_right L B]
  have h' := atPoint_enlarge (liftPair (p n)) leL leB N (t,y)
  have eq : oldAt (p n) L B N t y = atPoint (liftPair (p n)) L B N (t,y) := by
    rw [← old_eq,← center_eq,atPoint]
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg N)) (le_refl (e n))).trans
    (hn.trans (eq.le.trans h'))

/-- The weak positive-volume condition requires no measurable choice of constants. -/
def Seen (p : ℕ → ManyLog.Pair.{0} α γ) : Prop :=
  ¬ ∀ᵐ z ∂domain 1, ¬ AtCenter p z.1 z.2

theorem seen_of_all (a : ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ y : ℝ, |y| ≤ 1 → AtCenter p t y) :
    Seen p := by
  intro h
  have bad : ∀ᵐ _z ∂domain 1, False :=
    (in_domain.and h).mono (fun z hz => hz.2 (a z.1 hz.1.1 z.2 hz.1.2))
  have zero : (domain 1) univ = 0 := by simpa [ae_iff] using bad
  have e := domain_volume
  rw [measureReal_def,zero,ENNReal.toReal_zero] at e
  norm_num at e

theorem positive_cutoff (seen : Seen p) :
    ∃ j, 0 < (domain 1).real (goodCenters (fun n => liftPair (p n)) j) := by
  by_contra! no
  have zero : (domain 1) (⋃ j, goodCenters (fun n => liftPair (p n)) j) = 0 := by
    refine measure_iUnion_null fun j => ?_
    by_contra hne
    exact (not_lt.mpr (no j)) (ENNReal.toReal_pos hne (measure_ne_top _ _))
  have h : ∀ᵐ z ∂domain 1, z ∉ ⋃ j, goodCenters (fun n => liftPair (p n)) j := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using zero
  exact seen (h.mono fun _ hz hp => hz (included hp))

/-- The returned index q is for the countable list Cutoff D k q.
The threshold in the lower bound is exactly that index's value. -/
theorem selected_ancestors (seen : Seen p) (hH : 32 ≤ H) (hD : 2*(2*H+4) ≤ D) :
    ∃ q : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, Below (fun _ => a*N)
      (fun n => ∑ i ∈ band N, ancestor H D (Cutoff D (powerIndex α γ) q) (p n) i) := by
  let S := fun n => liftPair (p n)
  let inst (n : ℕ) : @IsProbabilityMeasure (p n).Ω (p n).space (S n).Q := (S n).law.1
  obtain ⟨j,hj⟩ := positive_cutoff seen
  let U := goodCenters S j
  let L := (j.1:ℝ)+1
  let c := 1/((j.2.1:ℝ)+1)
  let k := powerIndex α γ
  have hL : 0 < L := by unfold L; positivity
  have hc : 0 < c := by unfold c; positivity
  have hD' : 0 < D := by linarith
  have hf := factor_pos hD' hL k
  have hU : 0 < (domain 1).real U := hj
  refine ⟨j.1,(domain 1).real U*c/factor D L k,div_pos (mul_pos hU hc) hf,?_⟩
  filter_upwards [eventually_ge_atTop j.2.2,small_indices L] with N hN hs
  let f (n : ℕ) := atPoint (S n) L L N
  have low : Lower ((domain 1).real U * (c*N)) (fun n => ∫ z, f n z ∂domain 1) := by
    apply lower_on_subset (goodCenters_meas S j) (by positivity)
    · exact fun n => original_int (S n).law.2 L L k N
    · exact fun n => original_nonneg (S n).Q (S n).X (S n).Y L L k N
    intro z hz
    exact mem_iInter.mp (mem_iInter.mp hz N) hN
  have localized' : Lower ((domain 1).real U*c/factor D L k * N)
      (fun n => sampled (S n) H D (threshold D L L k) N) := by
    rw [show (domain 1).real U*c/factor D L k * N =
      (domain 1).real U*(c*N)/factor D L k by ring]
    refine transfer_lower hf low (fun n => ?_)
    rw [← sampled_eq]
    exact sum_move (S n).law.2 hH hD hL N hs
  obtain ⟨e,_,lim,bound⟩ := localized'
  exact ⟨e,lim,by simpa only [S,sampled_eq_many,Cutoff,L,k] using bound⟩

end Unified.Gain37
