import DS5Sections
import Unified.DotTakeover.Boxed24

/-! From reads of a backward martingale at its pole to the local moment
    theorem. The heat lower bound uses the accepted boxed-heat-means proof.
    The remaining stochastic input names exactly the endpoint identification
    and a maximal increment estimate, not positive source or growth events. -/
noncomputable section
open MeasureTheory Set Filter Real Topology Unified Unified.Stable
open scoped NNReal ENNReal
namespace DS5.Box
set_option maxHeartbeats 2400000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {g : Ω → FiniteMeasure ℝ}
  {q γ K c C L : ℝ}

def pole (g : Ω → FiniteMeasure ℝ) (p : XY) (ω : Ω) :=
  HeatStart.evolve (g ω) p.1 p.2

/-- Each endpoint can use its own null set. A martingale only on the
    interval up to its pole can be held constant afterwards. Z bounds the
    terminal increment and can be the running supremum from the clock lemma. -/
def PoleReads (P : Measure Ω) (F : Filtration ℝ≥0 m) (g : Ω → FiniteMeasure ℝ)
    (u : Paths.Field Ω) (γ q K : ℝ) : Prop :=
  ∀ᵐ p ∂area, ∃ (H : ℝ≥0 → Ω → ℝ) (Z : Ω → ℝ), Martingale H F P ∧
    H 0 =ᵐ[P] pole g p ∧ H p.1 =ᵐ[P] (fun ω => fld u (ω,p)) ∧
    (∀ᵐ ω ∂P, |H p.1 ω - H 0 ω| ≤ Z ω) ∧
    Integrable (fun ω => (Z ω)^q) P ∧
    ∀ᵐ ω ∂P, P[(fun x => (Z x)^q) | F 0] ω ≤ K * (1+(H 0 ω)^(q*γ))

def ceiling (C γ q K : ℝ) := (2*C)^q + 2^q * (K*(1+C^(q*γ)))

theorem ceiling_nonneg (hc : 0 < C) (hk : 0 ≤ K) (γ q : ℝ) :
    0 ≤ ceiling C γ q K := by unfold ceiling; positivity

theorem power_split {x z : ℝ} (hc : 0 ≤ C) (hz : 0 ≤ z) (hx : 0 ≤ x)
    (h : x ≤ C+z) (hq : 0 < q) : x^q ≤ (2*C)^q + 2^q * z^q := by
  rcases le_total z C with a|a
  · exact (rpow_le_rpow hx (by linarith : x ≤ 2*C) hq.le).trans
      (le_add_of_nonneg_right (by positivity))
  · have h' := rpow_le_rpow hx (by linarith : x ≤ 2*z) hq.le
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hz] at h'
    exact h'.trans (le_add_of_nonneg_left (by positivity))

theorem poles_to_bounds (hu : Paths.PredictableField F.predictable u)
    (ht : PoleReads P F g u γ q K) (hk : 0 ≤ K) (hg : 0 ≤ γ) (hq : 0 < q)
    (hc : 0 < c) (hc' : c ≤ C)
    (hbox : ∀ᵐ p ∂area, ∀ᵐ ω ∂P, c ≤ pole g p ω ∧ pole g p ω ≤ C) :
    FieldBounds P F u q (c/8) (ceiling C γ q K) := by
  have hp : 0 < C := hc.trans_le hc'
  apply field_bounds (C:=C) hu
  · filter_upwards [ht,hbox] with p h ht'
    obtain ⟨H,_,hm,h0,he,_⟩ := h
    refine ⟨(hm.integrable _).congr he,?_⟩
    have e := ((condExp_congr_ae (m:=F 0) he).symm.trans
      (hm.condExp_ae_eq (show 0 ≤ p.1 from bot_le))).trans h0
    filter_upwards [e,ht'] with ω he' hw
    rw [he']
    exact hw
  · filter_upwards [ht,hbox] with p h ht'
    obtain ⟨H,Z,hm,h0,he,hz,iz,hk'⟩ := h
    let U := fun ω => fld u (ω,p)
    let V := fun ω => (Z ω)^q
    let B := fun _ : Ω => (2*C)^q
    have im : Integrable B P := integrable_const _
    have un : ∀ ω, 0 ≤ U ω := fun ω => (u p.1 ω p.2).coe_nonneg
    have ub : (fun ω => (U ω)^q) ≤ᵐ[P] B + (2:ℝ)^q • V := by
      filter_upwards [ht',h0,he,hz] with ω hx hstart hend hd
      have hz' := (abs_nonneg _).trans hd
      have hle := (abs_le.mp hd).2
      change H p.1 ω = U ω at hend
      exact power_split hp.le hz' (un ω) (by linarith [hx.2]) hq
    have i : Integrable (fun ω => (U ω)^q) P := by
      have mU : Measurable U := (field_meas hu).comp (measurable_id.prodMk measurable_const)
      apply (im.add (iz.smul ((2:ℝ)^q))).mono' (mU.pow_const q).aestronglyMeasurable
      filter_upwards [ub] with ω hw
      rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (un ω) _)]
      exact hw
    refine ⟨i,?_⟩
    have hnon : 0 ≤ᵐ[P] (fun ω => (U ω)^q) := ae_of_all _ fun ω => rpow_nonneg (un ω) q
    filter_upwards [condExp_nonneg (m:=F 0) hnon,
      condExp_mono (m:=F 0) i (im.add (iz.smul ((2:ℝ)^q))) ub,
      condExp_add im (iz.smul ((2:ℝ)^q)) (F 0),condExp_smul (μ:=P) ((2:ℝ)^q) V (F 0),
      hk',h0,ht'] with ω hn hl had hsm hi hstart hw
    rw [had,Pi.add_apply,hsm,Pi.smul_apply,smul_eq_mul] at hl
    have hB : P[B | F 0] ω = (2*C)^q := by unfold B; rw [condExp_const (F.le 0)]
    rw [hB] at hl
    have hinc := rpow_le_rpow ((hc.le.trans hw.1).trans_eq hstart.symm)
      (hstart.trans_le hw.2) (mul_nonneg hq.le hg)
    refine ⟨hn,hl.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_
      (rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) q)))⟩
    exact hi.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinc) hk)

/-- No growth premise on the original or on the edited field.
    c, C here come from the production heat-kernel estimate. -/
theorem uniform_fields (hL : 0 < L) (hg : 0 < γ) (hq : 0 < q) (hk : 0 ≤ K) :
    ∃ d H : ℝ, 0 < d ∧ 0 ≤ H ∧
      ∀ (g : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω),
      (∀ᵐ ω ∂P, g ω ∈ Local18.box L) → Paths.PredictableField F.predictable u →
      PoleReads P F g u γ q K → FieldBounds P F u q d H := by
  obtain ⟨c,C,hc,hcc,heat⟩ := SHEUnified.Group24.Boxed.boxed_heat_means hL
  refine ⟨c/8,ceiling C γ q K,by positivity,ceiling_nonneg (hc.trans_le hcc) hk _ _,?_⟩
  intro g u hb hu ht
  refine poles_to_bounds hu ht hk hg.le hq hc hcc ?_
  filter_upwards [area_mem] with p hp
  filter_upwards [hb] with ω hw
  exact heat (g ω) hw p.1 hp.1 p.2 hp.2

theorem stable_from_poles [F.IsComplete P] (a : Index) (hL : 0 < L)
    (hg : 1/a.val ≤ γ) (hg' : γ < 1) (hj : a.val*γ < q) (hq : q < a.val)
    (hk : 0 ≤ K) :
    ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : MarkedPRM a P F) (g : Ω → FiniteMeasure ℝ) (u : Paths.Field Ω) (ξ : ℝ),
      0 < ξ → ξ ≤ ξ₀ → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
      Paths.PredictableField F.predictable u → PoleReads P F g u γ q K →
      let S := actualMass D ε ξ γ u
      Integrable S P ∧ Integrable (fun ω => (S ω)^q) P ∧
      ∀ᵐ ω ∂P, c ≤ P[S | F 0] ω ∧ P[(fun x => (S x)^q) | F 0] ω ≤ C := by
  have ha : 0 < a.val := zero_lt_one.trans a.property.1
  have hγ := (div_pos zero_lt_one ha).trans_le hg
  obtain ⟨d,H,hd,hh,field⟩ := uniform_fields (P:=P) (F:=F) hL hγ
    ((mul_pos ha hγ).trans hj) hk
  obtain ⟨ξ₀,hpos,h⟩ := stable_uniform (P:=P) (F:=F) a hg hg' hj hq hd hh
  refine ⟨ξ₀,hpos,?_⟩
  filter_upwards [h] with ε he
  obtain ⟨he',c,C,hc,hC,hb⟩ := he
  exact ⟨he',c,C,hc,hC,fun D g u ξ hp hl hs hu ht =>
    hb D u ξ hp hl hu (field g u hs hu ht)⟩

#print axioms power_split
#print axioms poles_to_bounds
#print axioms uniform_fields
#print axioms stable_from_poles
end DS5.Box
