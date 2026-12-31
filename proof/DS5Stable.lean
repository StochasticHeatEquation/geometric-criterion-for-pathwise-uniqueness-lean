import DS5Control

/-! Conditional first-source moments. All constants are chosen before the
    field and start. No source integrability, first-site law, mark-field
    independence, positivity, or comparison with the translated field is assumed. -/
noncomputable section
open MeasureTheory Set Filter Topology Real Unified Unified.Stable
open DS5.Marks DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 2200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} {ε ξ γ q d R H : ℝ} {u : Paths.Field Ω}

theorem conditional_arithmetic (G : MeasurableSpace Ω) (hm : G ≤ m)
    (A Q I X Y : Ω → ℝ) (ia : Integrable A P) (iq : Integrable Q P)
    (ii : Integrable I P) (ix : Integrable X P) (iy : Integrable Y P)
    {r k c e : ℝ} (hr : 0 < r) (hk : 0 < k) (hc : 0 ≤ c) (he : 0 ≤ e)
    (mean0 : ∀ᵐ ω ∂P, 8*d ≤ P[A | G] ω)
    (pow0 : ∀ᵐ ω ∂P, P[Q | G] ω ≤ H)
    (hR : ∀ᵐ ω ∂P, R * P[I | G] ω ≤ d) (hH : c*H ≤ d)
    (bounds : ∀ᵐ ω ∂P, r/2 * A ω ≤ r*d + (r*R)*I ω + (c*r)*Q ω + k*X ω ∧
       Y ω ≤ e*r + (e*r)*Q ω) :
    ∀ᵐ ω ∂P, (r*d)/k ≤ P[X | G] ω ∧ P[Y | G] ω ≤ e*r*(1+H) := by
  have ib : Integrable (fun _ : Ω => r*d) P := integrable_const _
  have iz : Integrable (fun _ : Ω => e*r) P := integrable_const _
  let C := (fun _ : Ω => r*d) + (r*R) • I
  have iC : Integrable C P := ib.add (ii.smul (r*R))
  have iD := iC.add (iq.smul (c*r))
  have ineq := condExp_mono (m:=G) (ia.smul (r/2)) (iD.add (ix.smul k))
    (bounds.mono fun _ h => h.1)
  have ineq' := condExp_mono (m:=G) iy (iz.add (iq.smul (e*r)))
    (bounds.mono fun _ h => h.2)
  filter_upwards [mean0,pow0,hR,ineq,ineq',condExp_add iD (ix.smul k) G,
    condExp_add iC (iq.smul (c*r)) G,condExp_add ib (ii.smul (r*R)) G,
    condExp_add iz (iq.smul (e*r)) G,condExp_smul (μ:=P) (r/2) A G,
    condExp_smul (μ:=P) (r*R) I G,condExp_smul (μ:=P) (c*r) Q G,
    condExp_smul (μ:=P) k X G,condExp_smul (μ:=P) (e*r) Q G]
    with ω ha hq hi lo up h₁ h₂ h₃ h₄ sa si sq sx su
  have hC : P[C | G] ω = r*d + (r*R)*P[I | G] ω := by
    unfold C
    rw [h₃,Pi.add_apply,condExp_const hm,si,Pi.smul_apply,smul_eq_mul]
  rw [h₁,Pi.add_apply,h₂,Pi.add_apply,hC,sa,sq,sx,Pi.smul_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul] at lo
  rw [h₄,Pi.add_apply,condExp_const hm,su,Pi.smul_apply,smul_eq_mul] at up
  constructor
  · apply (div_le_iff₀ hk).mpr
    have b1 := mul_le_mul_of_nonneg_left ha (half_pos hr).le
    have b2 := mul_le_mul_of_nonneg_left hi hr.le
    have b3 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq hc).trans hH) hr.le
    linarith only [b1,b2,b3,lo]
  · have b := mul_le_mul_of_nonneg_left hq (mul_nonneg he hr.le)
    linarith only [up,b]

/-- Normalized area reads of the original field. The u hypotheses below
    do not refer to the mark change, the selected point, or the source. -/
structure FieldBounds (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (u : Paths.Field Ω) (q d H : ℝ) : Prop where
  first_int : Integrable (fld u) (P.prod area)
  power_int : Integrable (fun x => (fld u x)^q) (P.prod area)
  first : ∀ᵐ ω ∂P, 8*d ≤ P[mean (fld u) | F 0] ω
  power : ∀ᵐ ω ∂P, P[mean (fun x => (fld u x)^q) | F 0] ω ≤ H

theorem stable_bounds [F.IsComplete P] (D : MarkedPRM a P F) (he : 0 < ε)
    (hξ : 0 < ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (hd : 0 < d) (hr : 0 < R) (hs : ξ^γ ≤ d^γ/2)
    (hsmall : R * rate a ε ≤ d) (htail : tailFactor q R * H ≤ d)
    (hu : Paths.PredictableField F.predictable u) (hb : FieldBounds P F u q d H) :
    let S := actualMass D ε ξ γ u
    Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
    ∀ᵐ ω ∂P, rate a ε*d / factor a ε γ d R ≤ P[S | F 0] ω ∧
      P[(fun x => (S x)^q) | F 0] ω ≤ ε^q * rate a ε * (1+H) := by
  let v := valAt a ε ξ γ u
  have hq' := zero_lt_one.trans hq
  have hv := pred_val a ε ξ γ hu
  have i := val_int_one (P:=P) he hξ.le hg.le hg'.le hu hb.first_int a
  have j := val_int (P:=P) he hξ.le hg.le hg'.le hq' hu hb.power_int a
  obtain ⟨i₁,i₂,ix,iy,ex,ey⟩ := First.campbell_pair D (markBox a ε) (window_end a ε)
    hv hq' i j
  have early := earlier_bound D (hit_meas D ε) hr.le hsmall (ae_of_all _ fun _ h => h)
  have ii : Integrable (flag (hit D ε)) P := (integrable_const _).indicator (hit_meas D ε)
  have b := integrate_compare D he hξ.le hg.le hg'.le hq hd hr hs hu hb.first_int hb.power_int
  have h := conditional_arithmetic (P:=P) (F 0) (F.le 0)
    (mean (fld u)) (mean (fun x => (fld u x)^q)) (flag (hit D ε))
    (comp D ε v) (comp D ε (fun x => v x^q))
    (mean_int hb.first_int) (mean_int hb.power_int) ii ix iy (rate_pos a he)
    (pos_factor a he hd hr γ) (c:=tailFactor q R) (inv_nonneg.mpr (rpow_nonneg hr.le _))
    (rpow_nonneg he.le q) hb.first hb.power early htail b
  refine ⟨i₁,i₂,?_⟩
  filter_upwards [ex,ey,h] with ω hx hy hh
  exact ⟨hh.1.trans_eq hx.symm,hy.trans_le hh.2⟩

theorem choose_tail (hq : 1 < q) (hd : 0 < d) (hh : 0 ≤ H) :
    ∃ R : ℝ, 0 < R ∧ tailFactor q R * H ≤ d := by
  have hp : 0 < H/d + 1 := add_pos_of_nonneg_of_pos (div_nonneg hh hd.le) zero_lt_one
  refine ⟨(H/d+1)^((q-1)⁻¹),rpow_pos_of_pos hp _,?_⟩
  rw [tailFactor,rpow_inv_rpow hp.le (sub_pos.mpr hq).ne',← div_eq_inv_mul]
  apply (div_le_iff₀ hp).mpr
  rw [mul_add,mul_div_cancel₀ _ hd.ne',mul_one]
  linarith

theorem choose_xi (hg : 0 < γ) (hd : 0 < d) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ ξ₀ → ξ^γ ≤ d^γ/2 := by
  have hp := half_pos (rpow_pos_of_pos hd γ)
  refine ⟨(d^γ/2)^(γ⁻¹),rpow_pos_of_pos hp _,fun ξ hξ hl => ?_⟩
  exact (rpow_le_rpow hξ.le hl hg.le).trans_eq (rpow_inv_rpow hp.le hg.ne')

/-- Original stable range, including γ=1/α. The fixed band is chosen
    before the start, the regularization, the field and the observation. -/
theorem stable_uniform [F.IsComplete P] (a : Index) (hg : 1/a.val ≤ γ) (hg' : γ < 1)
    (hj : a.val*γ < q) (_hq : q < a.val) (hd : 0 < d) (hh : 0 ≤ H) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : MarkedPRM a P F) (u : Paths.Field Ω) (ξ : ℝ), 0 < ξ → ξ ≤ ξ₀ →
        Paths.PredictableField F.predictable u → FieldBounds P F u q d H →
        let S := actualMass D ε ξ γ u
        Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
        ∀ᵐ ω ∂P, c ≤ P[S | F 0] ω ∧ P[(fun x => (S x)^q) | F 0] ω ≤ C := by
  have ha : 0 < a.val := zero_lt_one.trans a.property.1
  have hg0 := (div_pos zero_lt_one ha).trans_le hg
  have hq : 1 < q := ((div_le_iff₀' ha).mp hg).trans_lt hj
  obtain ⟨R,hr,hR⟩ := choose_tail hq hd hh
  obtain ⟨ξ₀,h0,hξ⟩ := choose_xi hg0 hd
  refine ⟨ξ₀,h0,?_⟩
  filter_upwards [self_mem_nhdsWithin,small_band a (R:=R) hd] with ε he hsmall
  change 0 < ε at he
  refine ⟨he,rate a ε*d / factor a ε γ d R,ε^q*rate a ε*(1+H),
    div_pos (mul_pos (rate_pos a he) hd) (pos_factor a he hd hr γ),
    mul_pos (mul_pos (rpow_pos_of_pos he _) (rate_pos a he)) (add_pos_of_pos_of_nonneg
      zero_lt_one hh),?_⟩
  intro D u ξ hpos hle hu hb
  exact stable_bounds D he hpos hg0 hg' hq hd hr (hξ ξ hpos hle) hsmall hR hu hb

#print axioms conditional_arithmetic
#print axioms stable_bounds
#print axioms choose_tail
#print axioms choose_xi
#print axioms stable_uniform
end DS5.Box
