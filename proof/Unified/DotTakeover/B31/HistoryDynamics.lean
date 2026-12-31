import Unified.DotTakeover.B31.HistoryProbe
import Unified.DotTakeover.B31.HistoryWhite
import Unified.RenewFull
import Unified.RenewMild
import Actual.WhiteLaw

/-! Original random-start equation -> integrated residual and the
probability approximation property, for both kinds of noise. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight SHEClosed.Weighted

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {v : Paths.Field Ω} {X : Paths.Process Ω} {ξ : Ω → FiniteMeasure ℝ}
    {Z : Ω → Space} {H : ℝ≥0 → Test → Ω → ℝ}

theorem local_of_mild (h : Shift.RandomPaths P F a ξ X v)
    (he : ∀ T, ∃ M, ∀ᵐ ω ∂P, Conv.Represents T (ξ ω) v M ω) : LocalField P v := by
  have hi : ∀ᵐ ω ∂P, ∀ n : ℕ, MemLp (Conv.field n v ω) 2 volume :=
    ae_all_iff.mpr fun n => (he n).choose_spec.mono fun _ hw => hw.1
  filter_upwards [hi,h.linear_clock] with ω hw hl T
  have hm : MemLp (fun z : ℝ × ℝ => (v z.1.toNNReal ω z.2 : ℝ)) 2 (Clock.spaceTime T) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (T : ℝ)
    rw [Conv.spaceTime_eq]
    refine ((hw n).restrict _).ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.preimage measurable_fst)] with p hp
    apply indicator_of_mem
    exact ⟨hp.1,hp.2.trans (by simpa using hn.le)⟩
  refine ⟨?_,?_⟩
  · simpa [Clock.power,SHEClosed.Weighted.field] using hl T
  · have hh := ENNReal.pow_lt_top (n:=2) hm.eLpNorm_lt_top
    rw [← norm_sq hm.aestronglyMeasurable] at hh
    simpa [SHEClosed.Weighted.field,Real.eNorm_eq_ofReal_abs] using hh

theorem dynamics_primitive (h : Shift.RandomPaths P F a ξ X v)
    (hz : represents P read Z v) (hs : Tests P H) (j : Jet)
    (hd : Shift.Dynamics P ξ X j.val (fun t => H t (flat (phi j))))
    {q : ℚ} (hq : 0 < (q:ℝ)) :
    ∀ᵐ ω ∂P, primitive j q (Z ω) - startTerm j q (ξ ω) = rampAt H (phi j) q ω := by
  let T := Real.toNNReal (q:ℝ)
  let M := fun ω (s : ℝ) => H s.toNNReal (flat (phi j)) ω
  have hb : TimeIBP P M (rampAt H (phi j)) :=
    horizon_ibp H (fun t => H t (flat (phi j))) _ (hs.path _) (hs.zero _) (hs.blocks _)
  have hc := h.current_pair T
  rw [show (T:ℝ) = (q:ℝ) from Real.coe_toNNReal _ hq.le] at hc
  filter_upwards [hd,hz,hc,hb.1,hb.2 q hq] with ω hd' hz' hc' hi hj
  have pair_eq (φ : ℝ →ᵇ ℝ) : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (q:ℝ)),
      pairing read φ (Z ω) s = Gaussian.pair (X s.toNNReal ω) φ := by
    filter_upwards [hc',ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hz'] with s hs ht
    rw [hs φ]
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy,mul_comm]
  let x := Gaussian.pair (ξ ω) j.val
  have he : primitive j q (Z ω) = ∫ t in (0:ℝ)..q, x + M ω t := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hq.le]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (pair_eq (phi j))] with t ht ht'
    have hw := (hd'.2 t.toNNReal).2.2.2
    rw [Real.coe_toNNReal _ ht'.1.le] at hw
    have hl : (∫ s in (0:ℝ)..t, pairing read (lap j) (Z ω) s) =
        ∫ s in Ioc (0:ℝ) t, Gaussian.drift X j.val ω s := by
      rw [intervalIntegral.integral_of_le ht'.1.le]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc_right ht'.2) (pair_eq (lap j)))
    unfold driftResidual
    rw [ht ht',hl]
    change Gaussian.pair (X t.toNNReal ω) j.val - _ = _
    rw [hw]
    dsimp only [x,M]
    abel
  obtain ⟨n,hn⟩ := exists_nat_gt (q:ℝ)
  have hi' : IntervalIntegrable (M ω) volume 0 q := (hi n).mono_set (by
    rw [uIcc_of_le hq.le,uIcc_of_le (hq.trans hn).le]
    exact Icc_subset_Icc le_rfl hn.le)
  rw [he,intervalIntegral.integral_add intervalIntegrable_const hi',hj,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact add_sub_cancel_left _ _

def jumpPair [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} (D : Stable.MarkedPRM α P F) (v : Paths.Field Ω) (ω : Ω) : State :=
  (path v ω,Limit.stable D ω)

structure Trace (P : Measure Ω) (a γ : ℝ) (Z : Ω → State)
    (H : ℝ≥0 → Test → Ω → ℝ) : Prop where
  tests : Tests P H
  risk : ∀ (N : ℕ) g, Good g → Risk P a γ g N Z (H N g)

def Original (P : Measure Ω) (ξ : Ω → FiniteMeasure ℝ) (Z : Ω → State)
    (H : ℝ≥0 → Test → Ω → ℝ) :=
  ∀ j : Jet, ∀ q : ℚ, 0 < (q:ℝ) → ∀ᵐ ω ∂P,
    primitive j q (Z ω).1 - startTerm j q (ξ ω) = rampAt H (phi j) q ω

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}

theorem white_local (h : Shift.WhiteEvolution W γ ξ X v) : LocalField P v := by
  apply local_of_mild h.paths
  intro T
  obtain ⟨M,_,hr⟩ := h.mild T
  exact ⟨M,hr⟩

theorem jump_local (h : Shift.JumpEvolution D γ ξ X v) : LocalField P v := by
  apply local_of_mild h.paths
  intro T
  obtain ⟨M,_,hr⟩ := h.mild T
  exact ⟨M,hr⟩

theorem white_trace (h : Admissible 2 γ)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (hw : Gaussian.Multiplier W 1 (amplitude (.power (α:=2)) γ v)) :
    Trace P 2 γ (whitePair W v) hw.noise := by
  refine ⟨white_tests hw,?_⟩
  intro N g hg ε he η hη
  obtain ⟨d,hd,h1,ht⟩ := white_small he hη
  exact ⟨d,hd,change_paths .power γ g coords (limit_rep hv hl) hv (Or.inr ⟨rfl,rfl⟩)
    (white_accurate .power h hv hw (white_record W) hg N he h1 ht)⟩

def Integrals (D : Stable.MarkedPRM α P F) (γ : ℝ) (v : Paths.Field Ω)
    (H : ℝ≥0 → Test → Ω → ℝ) :=
  ∀ g, Good g → Stable.Compensated D
    (Stable.timeMarkField 1 (amplitude (.power (α:=α.val)) γ v) g)
    (fun t => H t g) ∧ Adapted F (fun t => H t g) ∧ ∀ ω, IsCadlag fun t => H t g ω

theorem jump_trace (h : Admissible α.val γ)
    (hv : Paths.PredictableField F.predictable v) (hl : LocalField P v)
    (hi : Integrals D γ v H) : Trace P α.val γ (jumpPair D v) H := by
  have hr : Realized P F α.val (amplitude (.power (α:=α.val)) γ v) H :=
    Or.inr ⟨α,D,rfl,hi⟩
  refine ⟨realized_tests h.power h.sub hv hl hr,?_⟩
  intro N g hg ε he η hη
  obtain ⟨d,hd,ht⟩ := modulus_small (zero_lt_one.trans h.lower)
    (BridgeScale.C_lt_top α).ne he hη
  have hI : Stable.Compensated D
      (lift positive (target (.power (α:=α.val)) γ g (slices v))) (fun t => H t g) := by
    convert (hi g hg).1 using 1
    funext z
    simp [lift,positive,target,Stable.timeMarkField,slices,finalValue,amplitude]
  exact ⟨d,hd,change_paths .power γ g coords (limit_rep hv hl) hv (Or.inr ⟨rfl,rfl⟩)
    (jump_accurate (measurable_id.max measurable_const) (BridgeScale.C_lt_top α).ne
      (fun x => (BridgeScale.cost_scale α x).le) (stable_array (stable_record D)) .power h hg hv
      (target_borel .power h hg hv) hI EventuallyEq.rfl he ht)⟩

theorem white_original (h : Shift.WhiteEvolution W γ ξ X v)
    (hw : Gaussian.Multiplier W 1 (amplitude (.power (α:=2)) γ v)) :
    Original P ξ (whitePair W v) hw.noise := by
  intro j q hq
  have hf : Gaussian.IsTest j.val := ⟨j.property,j.val.hasCompactSupport⟩
  obtain ⟨hl,hd⟩ := h.equation j.val hf
  refine dynamics_primitive h.paths (limit_rep h.paths.predictable (white_local h))
    (white_tests hw) j ?_ hq
  have hg : Good (flat (phi j)) := flat_good (phi j)
  have eq : Gaussian.integrand 1 (amplitude (.power (α:=2)) γ v) (flat (phi j)) =
      Gaussian.integrand γ v (fun z => j.val z.2) := by
    ext t ω y
    simp only [Gaussian.integrand,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)] <;> rfl
  have hp : PredictableField F (Gaussian.integrand γ v (fun z => j.val z.2)) :=
    Gaussian.predictable_integrand h.paths.predictable γ
      (hf.1.continuous.measurable.comp measurable_snd)
  have integral_eq {U V : ℝ≥0 → Ω → ℝ → ℝ} (e : U = V)
      (p : PredictableField F U) (l : LocallySquareIntegrable P U)
      (p' : PredictableField F V) (l' : LocallySquareIntegrable P V) :
      localIntegral W p l = localIntegral W p' l' := by
    subst V
    rfl
  have hi := integral_eq eq (Gaussian.predictable_integrand hw.predictable 1 hg.1)
    (hw.testLocal hg) hp hl
  have hnoise : (fun t => hw.noise t (flat (phi j))) =
      (fun t ω => Real.sqrt 2 * localIntegral W hp hl t ω) := by
    funext t ω
    simp only [Gaussian.Multiplier.noise,dite_eq_left hg]
    exact congrArg (fun I : ℝ≥0 → Ω → ℝ => Real.sqrt 2 * I t ω) hi
  change Shift.Dynamics P ξ X j.val (fun t => hw.noise t (flat (phi j)))
  rw [hnoise]
  exact hd

theorem jump_original (h : Shift.JumpEvolution D γ ξ X v) (hi : Integrals D γ v H) :
    Original P ξ (jumpPair D v) H := by
  have hv := h.paths.predictable
  have ha : Admissible α.val γ :=
    ⟨α.property.1,α.property.2.le,h.admissible.1,h.admissible.2⟩
  intro j q hq
  have hf : Gaussian.IsTest j.val := ⟨j.property,j.val.hasCompactSupport⟩
  obtain ⟨I,hI,hd⟩ := h.equation j.val hf
  have hJ : Stable.Compensated D
      (Stable.timeMarkField 1 (amplitude (.power (α:=α.val)) γ v) (flat (phi j)))
      (fun t => H t (flat (phi j))) :=
    (hi (flat (phi j)) (flat_good (phi j))).1
  have eq : Stable.timeMarkField 1 (amplitude (.power (α:=α.val)) γ v) (flat (phi j)) =
      (fun z => Stable.markField γ v j.val z.1 z.2) := by
    ext z
    simp only [Stable.timeMarkField,Stable.markField,amplitude,Real.rpow_one]
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (NNReal.coe_nonneg _) _)] <;> rfl
  rw [eq] at hJ
  refine dynamics_primitive h.paths (limit_rep hv (jump_local h))
    (jump_trace ha hv (jump_local h) hi).tests j ?_ hq
  filter_upwards [hd,hI.unique hJ] with ω hd' he
  refine ⟨hd'.1,fun t => ?_⟩
  have het : I t ω = H t (flat (phi j)) ω := he t
  simpa only [het] using hd'.2 t

end SHEUnified.Group11.Fibre
