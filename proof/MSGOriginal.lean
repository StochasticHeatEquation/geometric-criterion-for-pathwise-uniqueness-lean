import MSGAssembly

/- The standalone result does not need the all-test error profiles used
   by the log-gain diagonal. Use only the errors in this fixed N list.
   The two probability inputs below are existing checked theorems,
   biased_from_majorant for the first visit and the physical point
   transfer for the second. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}

open ManyLog (Data Windows Sampling MaxSmall Below h band)
open VisitPair.ToMany (ordinary first_eq original_mass first_mass_eq)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right
variable {d : Data α γ} {W : Windows} {N i : ℕ} {p : ℕ → ManyLog.Pair.{w} α γ}

theorem first_grid (one : FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀)
    (tail : MaxSmall p) (visits : Visits d W N p) (hi : i ∈ band N) :
    Below (fun n => W.first * W.ancestor (p n) i) (fun n => W.firstMass (p n) i) := by
  let q := FirstWindow.requestOne.{w,w+1} one (powerIndex α γ) (W.u i) 2 1
    (W.u_pos i) (by norm_num) zero_lt_one
  have small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ θ y,
      Eligible q (p n).coef.ξ (p n).coef.A θ y →
      |q.original (p n).coef.ξ (p n).coef.A θ y / (p n).m| < ε := by
    intro ε hε
    filter_upwards [visits _ (half_pos hε)] with n hn
    rintro θ x ⟨hx,t,hξ,hA,hμ,hθ⟩
    have z := (hn i hi x hx (ordinary t) ⟨hξ,hA⟩).1 ⟨⟨t.supp,t.size⟩,hμ⟩
    rw [first_eq] at z
    change |1 * θ.down / (p n).m| < ε
    rw [hθ]
    exact visit_bound (p n).m_pos hε z
  obtain ⟨err,herr⟩ := envelope q _ _ _ (fun n => (p n).m_pos) small
  have hmass : (fun n => (p n).m) = (fun n => total (p n).inc) :=
    funext fun n => (original_mass (p n)).symm
  rw [hmass] at herr
  have hh : h i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hu : W.u i ≤ h i := div_le_self (by unfold h; positivity)
    (by linarith [W.H_large,W.D_large] : 1 ≤ W.D)
  obtain ⟨_,_,_,r,_,hr,low⟩ := biased_from_majorant
    (Ω:=fun n => (p n).Ω) (ms:=fun n => (p n).space)
    (P:=fun n => (p n).P) (F:=fun n => (p n).F)
    (d:=fun n => (p n).input) (b:=fun n => (p n).coef)
    (μ:=fun n => (p n).base) (ν:=fun n => (p n).inc)
    (X:=fun n => (p n).X) (Y:=fun n => (p n).Y)
    (v:=fun n => (p n).x) (v':=fun n => (p n).y) (win:=one)
    (fun n => (p n).upper) (fun n => (p n).lower)
    (fun n => by rw [original_mass]; exact (p n).m_pos)
    (W.u_pos i) hu hh rfl W.H_large W.first_pos W.C₀_pos herr
    (by simp only [original_mass]; exact tail)
  refine ⟨r,hr,?_⟩
  filter_upwards [low] with n hn
  rw [ToMany.ancestor_eq,first_mass_eq]
  rw [original_mass] at hn
  exact hn

theorem second_grid (tail : MaxSmall p) (visits : Visits d W N p)
    (hi : i ∈ band N) {l : ℕ} (hl : l < W.J d i) :
    Below (fun n => W.coeff d i * W.firstMass (p n) i)
      (fun n => W.sample d (p n) i l) := by
  apply ManyLog.below_of_tolerance
  intro ε hε
  have hm : Tendsto (fun n => W.coeff d i * W.largeMass (p n) i) atTop (𝓝 0) := by
    simpa only [Windows.largeMass,mul_zero] using
      (tail (W.massUnit α γ i) (W.mass_pos α γ i)).const_mul (W.coeff d i)
  have hU := W.mass_pos α γ i
  have hs := div_pos (half_pos hε) hU
  filter_upwards [hm.eventually (gt_mem_nhds (half_pos hε)),visits _ hs] with n hn hv
  have bound : W.coeff d i * W.largeMass (p n) i + ε/2 ≤ ε := by linarith
  refine (sub_le_sub_left bound _).trans (ManyLog.slab_bound
    (W.first_int d (p n) i) (W.sample_int d (p n) i l) ?_)
  intro t ht x hx
  obtain ⟨r⟩ := restart d W (p n) i l t x hl ht
  apply W.point_transfer d (p n) i l hl ht r (half_pos hε)
  intro o ho hstart
  have z := (hv i hi x (abs_le.mpr hx) o ho).2 hstart l hl
  have hz : o.secondErr W (W.dur d i l) (W.ht d i) ≤ ε/2 / W.massUnit α γ i * (p n).m :=
    max_le (mul_pos hs (p n).m_pos).le (sub_le_comm.mp z)
  rw [mul_comm]
  exact (le_div_iff₀ hU).mp ((div_le_iff₀ (p n).m_pos).mpr hz)

variable (d : Data α γ) {L cA : ℝ}

theorem grid_sum (one : FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀)
    (anc : LocalizedAt.{w} d L W.H W.D W.C₂ cA) :
    ∀ᶠ N : ℕ in atTop, (∀ i ∈ band N, 1 ≤ W.J d i) ∧
      ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p →
        Terminals L N p → Visits d W N p →
        Below (fun _ => W.second*W.first*cA*N) (fun n => ∑ i ∈ band N, W.values d p i n) := by
  filter_upwards [anc,ManyLog.band_large ((W.J_large d).eventually (eventually_ge_atTop 1))]
    with N hA hJ
  refine ⟨hJ,?_⟩
  intro p K hp tail hT hV
  have hanc := hA p K hp hT
  simp only [ancestor_eq W] at hanc
  exact ManyLog.sum_grids (N:=N) (J:=W.J d) (η:=W.η d) (W:=W.weight α γ)
    (A:=fun i n => W.ancestor (p n) i) (E:=fun i n => W.firstMass (p n) i)
    (S:=fun i l n => W.sample d (p n) i l)
    (fun i hi => ⟨hJ i hi,W.eta_positive d i,W.weight_pos α γ i⟩)
    W.first_pos W.second_pos hanc (fun _ hi => first_grid one tail hV hi)
    (fun _ hi _ hl => second_grid tail hV hi hl)

theorem many_samples_original (hL : 0 < L)
    (anc : LocalizedAncestorSum.{w} d L) (two : TwoVisits.{w} α γ) :
    ∃ W : Windows, W.lap = L ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        (∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
        ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p →
          Terminals L N p → Visits d W N p →
          ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
              ((W.J d i:ℝ)*W.η d i)⁻¹ *
                ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) := by
  obtain ⟨w₀,hL',_,hc,one,second,a,ha,hA⟩ := common_windows d hL anc two
  refine ⟨w₀,hL',hc,one,second,w₀.second*w₀.first*a,
    mul_pos (mul_pos w₀.second_pos w₀.first_pos) ha,?_⟩
  filter_upwards [grid_sum (W:=w₀) d one hA] with N hm
  refine ⟨hm.1,?_⟩
  intro p K hp tail terminal visit
  exact positive_loss (hm.2 p K hp tail terminal visit)

end Unified.ManySamples
