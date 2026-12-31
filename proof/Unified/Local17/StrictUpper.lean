import Unified.Local17.SmallTarget
import Unified.Local17.PhysicalRadius

/-! Maximum argument for r < 1, independent of estimates on returns.
For r ≥ 1, the penalized eigenfunction F - ε V cannot approach its
supremum either off the drift box or on that box. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

private theorem loss {Q : Measure State} (sub : Q univ ≤ 1)
    {g : State → ℝ} (i : Integrable g Q) {C a p : ℝ} (ca : 2*a ≤ C)
    (ha : 0 < a) (bd : ∀ ν, g ν ≤ C) (low : ∀ ν, g ν ≤ V ν)
    (hit : ENNReal.ofReal p ≤ Q {ν | V ν ≤ a}) (hp : 0 < p) :
    (∫ ν, g ν ∂Q) ≤ C - a*p := by
  let _ : IsFiniteMeasure Q := ⟨sub.trans_lt ENNReal.one_lt_top⟩
  let A := {ν | V ν ≤ a}
  have ma : MeasurableSet A := measurableSet_le (measurable_weight my mz (1/4) 8) measurable_const
  have mp : p ≤ Q.real A := by
    have u := ENNReal.toReal_mono (measure_ne_top Q A) hit
    rwa [ENNReal.toReal_ofReal hp.le] at u
  have j : Integrable (fun ν => C-g ν) Q := (integrable_const _).sub i
  have h (ν) (hν : ν ∈ A) : a ≤ C-g ν := by
    have v : g ν ≤ a := (low ν).trans hν
    linarith
  have le := setIntegral_ge_of_const_le_real ma (measure_ne_top Q A) h j.integrableOn
  have u := (mul_le_mul_of_nonneg_left mp ha.le).trans (le.trans
    (setIntegral_le_integral j (ae_of_all Q fun ν => sub_nonneg.mpr (bd ν))))
  rw [integral_sub (integrable_const _) i, integral_const, smul_eq_mul] at u
  have mass : Q.real univ ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top sub).trans_eq ENNReal.toReal_one
  linarith [mul_le_of_le_one_left (by linarith : 0 ≤ C) mass]

theorem strict_upper {K : Law} {k b q M r θ : ℝ} {F : State → ℝ}
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hq : q ∈ Ico (0:ℝ) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ q * V μ)
    (access : zoomAccess K k b) (lim : discreteLimit K k b r θ F) : r < 1 := by
  let _ : Nonempty State := inhabited_state
  by_contra! one
  let P := transition K k b
  obtain ⟨_,_,hn,_,tails,eig,_⟩ := lim
  have high : ∃ μ, 0 < F μ := by
    by_contra! h
    have lt : (1:ℝ) ≤ 0 := by
      apply hn.2
      rintro _ ⟨μ,rfl⟩
      simp [le_antisymm (h μ) (eig μ).1]
    exact one_pos.not_ge lt
  obtain ⟨x,hx⟩ := high
  let a := F x/4
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨p,hp,hit⟩ := small_access access hm ap
  obtain ⟨iv,B,bp,step⟩ := drift_step hb law hm hq.1 off
  have vp (μ) : 0 < V μ := weight_pos yp zn (1/4) 8 μ
  let H := B * M ^ (1/4:ℝ)
  have h0 : 0 ≤ H := by unfold H; positivity
  let ε := min (a / V x) (a*p/(2*(H+1)))
  have xp := vp x
  have ep : 0 < ε := by unfold ε; positivity
  have ex := (le_div_iff₀ xp).mp (show ε ≤ a / V x from min_le_left _ _)
  have eh := (le_div_iff₀ (by positivity : 0 < 2*(H+1))).mp
    (show ε ≤ a*p/(2*(H+1)) from min_le_right _ _)
  let g := fun μ => F μ - ε * V μ
  have gx : 2*a ≤ g x := by unfold g; unfold a at ex ⊢; linarith
  have low (μ) : g μ ≤ V μ :=
    (sub_le_self _ (mul_pos ep (vp μ)).le).trans (eig μ).2.1
  obtain ⟨L,lp,tail⟩ := ((eventually_gt_atTop (0:ℝ)).and (tails ε ep)).exists
  have bd : BddAbove (range g) := by
    refine ⟨L ^ (1/4:ℝ), ?_⟩
    rintro _ ⟨μ,rfl⟩
    by_cases h : μ ∈ box Y Z L
    · exact (low μ).trans ((weight_le yp zn (1/4) 8 μ).trans
        (Real.rpow_le_rpow (yp μ).le h.1 (by norm_num)))
    · exact (sub_nonpos.mpr (tail () μ h)).trans (Real.rpow_nonneg lp.le _)
  let C := ⨆ μ, g μ
  have ub (μ) : g μ ≤ C := le_ciSup bd μ
  have ca := gx.trans (ub x)
  let d := min a (min (a*p/2) (ε*(1-q)*a))
  have dp : 0 < d := by
    have e := sub_pos.mpr hq.2
    unfold d
    positivity
  obtain ⟨μ,hμ⟩ := exists_lt_of_lt_ciSup (show C-d < ⨆ ν, g ν from sub_lt_self C dp)
  change C - d < g μ at hμ
  have sm := subprob (K := K) (b := b) (fun ν => (law ν.val).1) k μ
  have gi : Integrable g (P μ) := (eig μ).2.2.1.sub ((iv μ).const_mul ε)
  have id : act P g μ = r*F μ - ε*act P V μ := by
    rw [← (eig μ).2.2.2]
    unfold act g P
    rw [integral_sub (eig μ).2.2.1 ((iv μ).const_mul _),integral_const_mul]
  have ge : g μ ≤ act P g μ + ε * (act P V μ - V μ) := by
    rw [id]
    change F μ - ε*V μ ≤ _
    linarith [le_mul_of_one_le_left (eig μ).1 one]
  by_cases h : μ ∈ box Y Z M
  · have bnd : act P V μ ≤ H :=
      (step μ).trans (mul_le_mul_of_nonneg_left ((weight_le yp zn (1/4) 8 μ).trans
        (Real.rpow_le_rpow (yp μ).le h.1 (by norm_num))) bp)
    have u : act P g μ ≤ C-a*p := loss sm gi ca ap ub low (hit μ h) hp
    have v : d ≤ a*p/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_left (sub_le_self (act P V μ) (vp μ).le |>.trans bnd) ep.le]
  · have t := subprob_const (P := P) (fun y => subprob (K := K) (b := b)
      (fun ν => (law ν.val).1) k y) μ
    have u : act P g μ ≤ C := by
      have m := integral_mono gi (t.1.const_mul C) (fun ν => (ub ν).trans_eq (mul_one C).symm)
      rw [integral_const_mul] at m
      exact m.trans (mul_le_of_le_one_right (by linarith) t.2)
    have da : d ≤ a := min_le_left _ _
    have va : a ≤ V μ := by linarith [low μ]
    have v : d ≤ ε*(1-q)*a := (min_le_right _ _).trans (min_le_right _ _)
    have z : act P V μ - V μ ≤ -(1-q)*a := by
      linarith [off μ h,mul_le_mul_of_nonneg_left va (sub_nonneg.mpr hq.2.le)]
    linarith [mul_le_mul_of_nonneg_left z ep.le]

end Unified.Local17.Physical
