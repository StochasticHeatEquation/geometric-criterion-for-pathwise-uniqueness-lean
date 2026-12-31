import Unified.AbsorbedSpectral.Diagonal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal CompactlySupported Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Local17 Local17.Physical
open Unified.Local19
open SHEUnified.K3
universe v
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic Pair.m Pair.pr Pair.rc Pair.ic

variable {i : Option Stable.Index} {γ : ℝ} {r r1 : ℝ≥0} {Φ : FM → ℝ} {b : ℕ → ℝ} {c : ℝ}

theorem powerIndex_nonneg (i : Option Stable.Index) (hγ : γ < 1) :
    0 ≤ powerIndex (orderedAlpha i) γ := by
  cases i with
  | none => exact (Fixed.exponent_pos (by norm_num : (1:ℝ) < 2) le_rfl hγ).le
  | some a => exact (Fixed.exponent_pos a.property.1 a.property.2.le hγ).le

theorem chartData_of_uniformExtensions {u : ℕ → FM → ℝ}
    (h : Theory06.Vague.uniformExtensions Theory06.Vague.embed u Φ) : chartData Φ := by
  intro L
  obtain ⟨g,l,hg,hl,hu⟩ := h L
  exact ⟨l,hl⟩

/-- The original fixed-control absorbed spectral identity, on the actual
sequence of common-driver power solutions and its prescribed joint cut law.
The spectral witness is used only through its explicitly stated
nonnegativity, normalization bound, measurability and bounded-Y charts. -/
theorem absorbed_spectral_identity (a : chartData Φ)
    (mΦ : Measurable Φ) (hΦ : ∀ μ, 0 ≤ Φ μ ∧ Φ μ ≤ wide μ)
    (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : r ∈ Ioo (0:ℝ≥0) 1) (hr1 : r < r1) (ht : r1 < 1)
    (_hc : 0 < c) (hb : Tendsto b atTop (𝓝 c))
    (w : ℕ → RawPair.{v} i γ) (Q : ℕ → ProbabilityMeasure Slice) (R : ProbabilityMeasure Slice)
    (rec : ∀ n, GlobalRecords (powerIndex (orderedAlpha i) γ) (r:ℝ) (w n) (Q n))
    (lim : Tendsto Q atTop (𝓝 R))
    (err : Tendsto (fun n => errorSup Φ (powerIndex (orderedAlpha i) γ) (r:ℝ) (r1:ℝ)
      (b n) (w n)) atTop (𝓝 0)) :
    (∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2) ∧
    ∀ f : ℝ → ℝ, control f → ∀ᵐ z ∂(R : Measure Slice),
      identityAt (chartValue a) γ c f (read z.1.1) (read z.1.2) := by
  let k := powerIndex (orderedAlpha i) γ
  have hk : 0 ≤ k := powerIndex_nonneg i hg.2
  have past := fun n => GlobalRecords.past (w n) hg (rec n)
  refine ⟨raw_limiting_levels past lim,?_⟩
  intro f hf
  let ft : Theory06.Vague.Test := ⟨⟨f,hf.1.continuous⟩,hf.2.1⟩
  let fB : AbsorptionSign.Test := ft.toBoundedContinuousFunction
  have sf : HasCompactSupport (⇑fB) := hf.2.1
  have nf : ∀ y, 0 ≤ fB y := hf.2.2
  choose x mx map repr using past
  let p (n : ℕ) := scaledReady (w n) hr
  have cut : ∀ n, CutRecord (p n) (x n) (Q n) := by
    intro n
    apply scaledReady_cut_record (w n) hr (x:=x n)
    · have h := mx n
      change Measurable[(w n).F ((r:ℝ).toNNReal)] (x n) at h
      rwa [Real.toNNReal_coe] at h
    · exact map n
    · exact repr n
  let δ := shortDuration r r1
  have hd (n : ℕ) : 0 < δ n := shortDuration_pos hr1 ht n
  have hδ (n : ℕ) : (δ n:ℝ) ≤ 1/2 := by
    exact_mod_cast shortDuration_le_half r r1 n
  have hδ1 (n : ℕ) : δ n < 1 := NNReal.coe_lt_coe.mp (lt_of_le_of_lt (hδ n) (by norm_num))
  let t (j : ℕ) : ℝ := ((r+(1-r)*δ j : ℝ≥0):ℝ)
  have htime (j : ℕ) : t j ∈ Icc (r:ℝ) (r1:ℝ) := by
    exact_mod_cast shortDuration_time hr1 ht j
  have pos (j : ℕ) : t j ∈ Ioo (0:ℝ) 1 :=
    ⟨(NNReal.coe_pos.mpr hr.1).trans_le (htime j).1,
      (htime j).2.trans_lt (by exact_mod_cast ht)⟩
  have row_eq (n j : ℕ) (a : (p n).w.Ω) :
      rowError p Φ b δ n j a =
       |Φ (zoomed k (t j) (w n).X a)-b n*Φ (zoomed k (t j) (w n).U a)| := by
    unfold rowError
    rw [show (p n).terminal (δ j) 0 a = zoomed k (t j) (w n).X a from
      scaledReady_terminal (w n) hr (hδ1 j) a 0,
      show (p n).terminal (δ j) 1 a = zoomed k (t j) (w n).U a from
      scaledReady_terminal (w n) hr (hδ1 j) a 1]
  have hi (n j : ℕ) : Integrable (rowError p Φ b δ n j) (p n).w.P := by
    have h := raw_error_integrable (k:=k) (w n) (pos j) mΦ hΦ hg (b n)
    exact h.congr (ae_of_all _ fun a => (row_eq n j a).symm)
  let e (n : ℕ) := errorSup Φ k (r:ℝ) (r1:ℝ) (b n) (w n)
  have he (n j : ℕ) : (∫ a, rowError p Φ b δ n j a ∂(p n).w.P) ≤ e n := by
    have h := raw_error_le_sup (k:=k) (w n) (htime j) (NNReal.coe_pos.mpr hr.1)
      (show (r1:ℝ)<1 by exact_mod_cast ht) hk mΦ hΦ hg (b n)
    change error Φ k (b n) (t j) (w n) ≤ e n at h
    have eq : (∫ a, rowError p Φ b δ n j a ∂(p n).w.P) =
        error Φ k (b n) (t j) (w n) := integral_congr_ae (ae_of_all _ (row_eq n j))
    rwa [eq]
  obtain ⟨J,hJ,hD,hsp⟩ := diagonal_spectral (i:=i) (f:=fB) sf nf δ hd
    (shortDuration_zero r r1) mΦ hi he err
  have hdata := shortLimitData_of_spectral (i:=i) (f:=fB) sf nf
    (δ:=fun n => δ (J n)) (fun n => hd (J n)) hg cut lim hD (fun n => hδ (J n)) hsp
  have ha : 0 ≤ orderedAlpha i := by
    cases i with
    | none => norm_num [orderedAlpha]
    | some a0 => exact (zero_lt_one.trans a0.property.1).le
  have hγ : 0 ≤ γ := (div_nonneg zero_le_one ha).trans hg.1
  have hlim := (absorbed_limit a ⟨hγ,hg.2⟩ hf hb hdata lim).2
  exact hlim

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.absorbed_spectral_identity
