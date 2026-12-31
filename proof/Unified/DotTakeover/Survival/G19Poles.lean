import Unified.DotTakeover.Survival.G19Interval

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

open Unified.Local18

/-- The heat mass in the next window, in excess of the far-tail allowance. -/
def excess (d h g : ℝ) := max (g - smallFee d * h) 0

def poleCharge {S : Type*} (H G : S → ℝ) (d j l : ℝ) (z : S) :=
  Real.exp (-(l*H z)) * (excess d (H z) (G z))^j

def capped {S : Type*} (H G : S → ℝ) (b : ℝ) :=
  {z | H z ≤ b}.indicator G

variable {d j C h g b : ℝ}

set_option maxHeartbeats 700000 in
theorem one_pole (hd : 0 < d) (hj : 1 ≤ j) (hb : 0 < b) (hh : 0 ≤ h)
    (gh : g ≤ h) {x : ℝ} (cx : x = if h ≤ b then g else 0) :
    ∃ n : ℕ, let l := Unified.Local18.probe b n
      smallFee d ^ (j-1) * max (x-2*smallFee d*h) 0 ≤
      Real.exp 2 * l^(j-1) * (Real.exp (-(l*h)) * excess d h g ^ j) := by
  have hu := smallFee_pos d
  have e0 : 0 ≤ excess d h g := le_max_right _ _
  by_cases z : x ≤ 2*smallFee d*h
  · refine ⟨0,?_⟩
    dsimp only
    rw [max_eq_right (sub_nonpos.mpr z),mul_zero]
    unfold Unified.Local18.probe
    positivity
  have p : 2*smallFee d*h < x := lt_of_not_ge z
  have px : 0 < x := lt_of_le_of_lt (by positivity) p
  split_ifs at cx with up
  · subst x
    have ph := px.trans_le gh
    have he : smallFee d*h ≤ excess d h g :=
      (show smallFee d*h ≤ g-smallFee d*h by linarith).trans (le_max_left _ _)
    have hpos := (mul_pos hu ph).trans_le he
    obtain ⟨n,l,u⟩ := probe_cover ph up
    let q := Unified.Local18.probe b n
    have hq : 0 < q := by unfold q Unified.Local18.probe; positivity
    have price : (smallFee d ^ (j-1) * max (g-2*smallFee d*h) 0) * h^(j-1) ≤
        excess d h g ^ j := by
      rw [mul_right_comm, ← Real.mul_rpow hu.le ph.le]
      refine (mul_le_mul (Real.rpow_le_rpow (mul_pos hu ph).le he (sub_nonneg.mpr hj))
        (max_le_max (by linarith [mul_pos hu ph] : g-2*smallFee d*h ≤ g-smallFee d*h)
          (le_refl (0:ℝ))) (le_max_right _ _) (Real.rpow_nonneg hpos.le _)).trans_eq ?_
      change excess d h g ^ (j-1) * excess d h g = _
      rw [← Real.rpow_add_one hpos.ne',sub_add_cancel]
    refine ⟨n,?_⟩
    dsimp only
    have u0 : 0 ≤ smallFee d ^ (j-1) * max (g-2*smallFee d*h) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    refine (le_mul_of_one_le_left u0 (probe_lower hj hq ph l u)).trans ?_
    unfold probeWeight
    calc
      _ = Real.exp 2 * q^(j-1) * (Real.exp (-(q*h)) *
          ((smallFee d ^ (j-1) * max (g-2*smallFee d*h) 0) * h^(j-1))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left price (Real.exp_pos _).le) (by positivity)
  · exact (px.ne' cx).elim

def poleBound {S : Type*} [MeasurableSpace S] (W : Measure S) (H G : S → ℝ)
    (d j C m : ℝ) (n : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ clockFactor d * K ≤ C ∧
    ∀ i : ℕ, let l := Unified.Local18.probe (barrier d j C n) i
      Integrable (poleCharge H G d j l) W ∧
      (∫ z, poleCharge H G d j l z ∂W) ≤ K * m * l^(1-(d+j))

set_option maxHeartbeats 1300000 in
theorem poles_to_contraction {S : Type*} [MeasurableSpace S] {W : Measure S}
    {H G : S → ℝ} {m next : ℝ} {n : ℕ} (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (hm : 0 ≤ m) (hh : 0 ≤ᵐ[W] H) (gh : G ≤ᵐ[W] H) (ih : Integrable H W)
    (ig : Integrable (capped H G (barrier d j C n)) W)
    (mh : (∫ z, H z ∂W) ≤ stepTime n * m)
    (avg : stepTime n / 2 * next ≤ ∫ z, capped H G (barrier d j C n) z ∂W)
    (budget : poleBound W H G d j C m n) :
    next ≤ 6*smallFee d * m := by
  classical
  obtain ⟨K,hk,lim,cost⟩ := budget
  have pu := smallFee_pos d
  have ps := stepTime_pos n
  have pb : 0 < barrier d j C n := by
    have := barrier_pos hc d j
    have := zero_lt_one.trans (ratio_gt_one hd)
    unfold barrier
    positivity
  let b := barrier d j C n
  let f := fun z => smallFee d ^ (j-1) * max (capped H G b z - 2*smallFee d * H z) 0
  let u := fun i z => Real.exp 2 * Unified.Local18.probe b i ^ (j-1) * poleCharge H G d j (Unified.Local18.probe b i) z
  have hp (i : ℕ) : 0 < Unified.Local18.probe b i := by unfold b Unified.Local18.probe; positivity
  have iq : (2:ℝ)^(-d) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd)
  have nf : 0 ≤ᵐ[W] f := ae_of_all _ fun _ => mul_nonneg (by positivity) (le_max_right _ _)
  have mf : AEStronglyMeasurable f W := by
    have ma := (ig.aemeasurable.sub (ih.const_mul (2*smallFee d)).aemeasurable).max
      (aemeasurable_const (b:=(0:ℝ)))
    exact (aemeasurable_const.mul ma).aestronglyMeasurable
  have nu (i) : 0 ≤ᵐ[W] u i := by
    refine ae_of_all _ fun z => ?_
    have := hp i
    have he : 0 ≤ excess d (H z) (G z) := le_max_right _ _
    unfold u poleCharge
    positivity
  have cover : ∀ᵐ z ∂W, ∃ i, f z ≤ u i z := by
    filter_upwards [hh,gh] with z hz gz
    exact one_pole hd hj pb hz gz (x:=capped H G b z) (by simp [capped,Set.indicator,b])
  have price (i) : (∫ z, u i z ∂W) ≤
      Real.exp 2 * (K*m) * b^d * ((2:ℝ)^(-d))^i := by
    unfold u
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (cost i).2
      (show 0 ≤ Real.exp 2 * Unified.Local18.probe b i ^ (j-1) by have := hp i; positivity)).trans_eq ?_
    change Real.exp 2 * Unified.Local18.probe b i ^ (j-1) * (K*m*Unified.Local18.probe b i^(1-(d+j))) = _
    rw [show Real.exp 2 * Unified.Local18.probe b i ^ (j-1) * (K*m*Unified.Local18.probe b i^(1-(d+j))) =
      Real.exp 2 * (K*m) * (Unified.Local18.probe b i ^ (j-1) * Unified.Local18.probe b i^(1-(d+j))) by ring,
      probe_power pb]
    ring
  obtain ⟨fi,fc⟩ := covered_budget (by unfold b; positivity) (by positivity) iq nf mf nu
    (fun i => (cost i).1.const_mul _) cover price
  have x : (∫ z, f z ∂W) ≤ smallFee d ^ j * stepTime n * m := by
    refine fc.trans ?_
    rw [← barrier_price hd hc j n]
    change _ ≤ C * b^d * m
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right lim (Real.rpow_nonneg pb.le _)) hm)
    unfold clockFactor
    exact le_of_eq (by ring)
  have pc := Real.rpow_pos_of_pos pu (j-1)
  have below : smallFee d ^ (j-1) *
      ((∫ z, capped H G b z ∂W) - 2*smallFee d*(∫ z, H z ∂W)) ≤ ∫ z, f z ∂W := by
    rw [← integral_const_mul, ← integral_sub ig (ih.const_mul (2*smallFee d)), ← integral_const_mul]
    exact integral_mono ((ig.sub (ih.const_mul (2*smallFee d))).const_mul _) fi
      (fun z => mul_le_mul_of_nonneg_left (le_max_left _ _) pc.le)
  have e : smallFee d ^ j = smallFee d^(j-1) * smallFee d := by
    rw [← Real.rpow_add_one pu.ne',sub_add_cancel]
  rw [e, mul_assoc (smallFee d ^ (j-1) * smallFee d), mul_assoc (smallFee d ^ (j-1))] at x
  have last := (mul_le_mul_iff_right₀ pc).mp (below.trans x)
  apply (mul_le_mul_iff_right₀ ps).mp
  unfold b at last
  linarith only [avg,last,mul_le_mul_of_nonneg_left mh pu.le]

theorem six_fee (d : ℝ) : stepRatio d * (6*smallFee d) < 1 := by
  have pq : 0 < stepRatio d := by unfold stepRatio; positivity
  unfold smallFee
  rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  linarith

end SHEUnified.Group19
end

#check @SHEUnified.Group19.excess
#print axioms SHEUnified.Group19.excess
#check @SHEUnified.Group19.poleCharge
#print axioms SHEUnified.Group19.poleCharge
#check @SHEUnified.Group19.capped
#print axioms SHEUnified.Group19.capped
#check @SHEUnified.Group19.one_pole
#print axioms SHEUnified.Group19.one_pole
#check @SHEUnified.Group19.poleBound
#print axioms SHEUnified.Group19.poleBound
#check @SHEUnified.Group19.poles_to_contraction
#print axioms SHEUnified.Group19.poles_to_contraction
#check @SHEUnified.Group19.six_fee
#print axioms SHEUnified.Group19.six_fee
#check @Unified.Local18.probe_cover
#print axioms Unified.Local18.probe_cover
#check @Unified.Local18.probe_lower
#print axioms Unified.Local18.probe_lower
#check @Unified.Local18.probe_power
#print axioms Unified.Local18.probe_power
#check @Unified.Local18.covered_budget
#print axioms Unified.Local18.covered_budget
#check @Unified.Local18.barrier_price
#print axioms Unified.Local18.barrier_price
