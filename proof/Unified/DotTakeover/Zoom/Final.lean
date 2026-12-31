import Unified.DotTakeover.Zoom.Profile

noncomputable section
open MeasureTheory Set Filter Unified
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open Unified.Local17.Physical (FM powerIndex)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v

theorem parameters_pos {α γ q : ℝ} (ha : RootAux.Admissible α γ)
    (hj : α*γ < q) (hq : q < α) :
    0 < powerIndex α γ ∧ 0 < q ∧ 0 < c₀ α (α*γ) q := by
  have hp := zero_lt_one.trans ha.lower
  have pos : 0 < q := (mul_pos hp ha.pos).trans hj
  have d : 0 < α - α*γ := by nlinarith [ha.sub]
  exact ⟨div_pos (by linarith [ha.upper]) (by positivity),pos,
    c₀_pos hp (hj.trans (hq.trans_le ha.upper)) pos⟩

/-- Uniform also in the physical offset, interval, start and observation time.
    The small-A branch uses only the conditional probability bound by one. -/
theorem final_interval_profile {α γ q b C M : ℝ} (ha : RootAux.Admissible α γ)
    (hj : α*γ < q) (hq : q < α) (hb : 0 < b) (hb' : b < 1) (hc : 0 < C)
    (hm : 0 < M) (short : ShortAt.{v} α γ (α*γ) q M) :
    let k := powerIndex α γ
    ∃ C' : ℝ, 0 < C' ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
        {d : ClockRoot.Driver P F α} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
        (B : Fixed α), SchemePath d B.scheme γ μ X u →
        ∀ s x : ℝ, 0 ≤ s → ∀ A : ℝ, 1 ≤ A →
        let E := {z | A < supProfile (X (s+b^N).toNNReal z) (b^N) k x}
        MeasurableSet[F (s+b^N).toNNReal] E ∧
        ∀ᵐ z ∂P.restrict (initial X b k s x C N),
          (P[flag E | F s.toNNReal]) z ≤ C' * A^(-q) := by
  intro k
  obtain ⟨hk,qp,cp⟩ := parameters_pos ha hj hq
  let c := c₀ α (α*γ) q
  let r := b^c
  let D := 2*comparison b k*(1+C)
  have gp := comparison_pos hb k
  have dp : 0 < D := by unfold D; positivity
  have rp : 0 < r := Real.rpow_pos_of_pos hb _
  have ru : r < 1 := Real.rpow_lt_one hb.le hb' cp
  have rp' := sub_pos.mpr ru
  refine ⟨D^q*(1+M/(1-r)),by positivity,?_⟩
  intro N _ Ω m P inst F fr fc d μ X u B sol s x hs A ha' E
  have ap := zero_lt_one.trans_le ha'
  have hh := pow_pos hb N
  have tm : MeasurableSet[F (s+b^N).toNNReal] E :=
    tail_meas (adapted sol) hh (pow_le_one₀ hb.le hb'.le) k x A _
  refine ⟨tm,?_⟩
  have me : MeasurableSet E := F.le _ _ tm
  have unit : 1 ≤ 1+M/(1-r) := le_add_of_nonneg_right (by positivity)
  rcases le_total A D with small|large
  · have one := prob_le_one (P:=P) (F.le s.toNNReal) me
    have p : 1 ≤ D^q*(1+M/(1-r))*A^(-q) := by
      rw [Real.rpow_neg ap.le,← div_eq_mul_inv,one_le_div (by positivity)]
      exact (Real.rpow_le_rpow ap.le small qp.le).trans (le_mul_of_one_le_right
        (by positivity) unit)
    filter_upwards [ae_restrict_of_ae one] with z hz using hz.trans p
  have ht : 2*comparison b k*C ≤ A :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)).trans large
  let bad (i : ℕ) := miss X (b^i) k (s+b^N) x s (s+b^N) (A/D)
  have row (i : ℕ) (hi : i ≤ N) :
      Cost P (F s.toNNReal) (bad i) (M/(A/D)^q*r^(N-i)) := by
    have len : s+b^N-s ≤ b^i := by
      rw [add_sub_cancel_left]
      exact pow_le_pow_of_le_one hb.le hb'.le hi
    have hit := clock_cost short qp sol (pow_pos hb i) hs
      (lt_add_of_pos_right s hh) le_rfl len (div_pos ap dp) x
    rw [add_sub_cancel_left,ancestor_ratio hb hi,pow_exchange b hb.le] at hit
    exact hit.mono (fun _ h => h) (by unfold r c; exact le_of_eq (by ring))
  have allBad := geometric_cost rp.le ru (by positivity : 0 ≤ M/(A/D)^q) bad N row
  have small := allBad.mono (profile_miss hb hb' hk.le hc ht ap X s x N)
    (le_refl _)
  have bound : M/(A/D)^q/(1-r) ≤ D^q*(1+M/(1-r))*A^(-q) := by
    rw [Real.div_rpow ap.le dp.le,Real.rpow_neg ap.le]
    calc
      _ = D^q*(M/(1-r))*(A^q)⁻¹ := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
        (by positivity)
  have p := local_cost (P:=P) (F.le s.toNNReal)
    (initial_meas (adapted sol) hb k s x C N) me small
  filter_upwards [p] with z hz using hz.trans bound

/-- V8 local-noise-change uses precisely this choice on the lower path. -/
theorem profile_threshold {C' p q : ℝ} (hc : 0 < C') (hp : 0 < p) (hq : 0 < q) :
    ∃ A : ℝ, 1 ≤ A ∧ C' * A^(-q) ≤ p/2 := by
  let t := 2*C'/p
  have ht : 0 < t := by unfold t; positivity
  let A := max 1 (t^(1/q))
  have hA : 1 ≤ A := le_max_left _ _
  have ha := zero_lt_one.trans_le hA
  have l := Real.rpow_le_rpow (by positivity : 0 ≤ t^(1/q)) (le_max_right 1 _) hq.le
  rw [← Real.rpow_mul ht.le,one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one] at l
  have ll : 2*C' ≤ A^q*p := (div_le_iff₀ hp).mp (by simpa [A,one_div] using l)
  refine ⟨A,hA,?_⟩
  rw [Real.rpow_neg ha.le,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [ll]

end Unified.DotTakeover.Zoom
