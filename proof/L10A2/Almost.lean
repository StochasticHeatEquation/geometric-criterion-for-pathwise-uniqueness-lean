import L10A2.Full

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 SHEUnified.R2 Unified.Stable Unified.Couple.Lip
set_option maxHeartbeats 600000

variable {O P : Option (ℝ × ℝ)} {D E : Dom} {r L δ : ℝ} {T S : ℝ≥0}
    {b u v f g : Pt → ℝ} {φ : ℝ → ℝ} {M N : Measure Pt} {a : Index}

def clip (L : ℝ) (b : Pt → ℝ) (p : Pt) := min L (max 0 (b p))

theorem clipped (hL : 0 ≤ L) (hb : Measurable b)
    (hc : ∀ᵐ p ∂strip T, 0 ≤ b p ∧ b p ≤ L) :
    Measurable (clip L b) ∧ Range L (clip L b) ∧ clip L b =ᵐ[strip T] b := by
  refine ⟨measurable_const.min (measurable_const.max hb),
    fun _ => ⟨le_min hL (le_max_left _ _),min_le_left _ _⟩,?_⟩
  filter_upwards [hc] with p hp
  rw [clip,max_eq_right hp.1,min_eq_right hp.2]

theorem flow_congr (D : Dom) (r : ℝ) (hf : f =ᵐ[strip T] g) :
    flow D r (strip T) f = flow D r (strip T) g := by
  funext p
  apply integral_congr_ae
  filter_upwards [hf] with q hq
  rw [hq]

theorem original_congr (hf : f =ᵐ[strip T] g) :
    Original D M T a δ f u ↔ Original D M T a δ g u := by
  have he : (fun q => f q * u q) =ᵐ[strip T] fun q => g q * u q :=
    hf.mul EventuallyEq.rfl
  unfold Original
  rw [flow_congr D 0 he]

theorem weighted_congr (a : Index) (δ r : ℝ) (u : Pt → ℝ) (hf : f =ᵐ[strip T] g) :
    weight r (potential a δ f) u =ᵐ[strip T] weight r (potential a δ g) u := by
  filter_upwards [hf] with p hp
  rw [weight,weight,potential,potential,hp]

theorem mild_congr (hf : f =ᵐ[strip T] g) :
    Mild D M T r (potential a δ f) u ↔ Mild D M T r (potential a δ g) u := by
  unfold Mild
  rw [flow_congr D r (weighted_congr a δ r u hf)]

theorem read_congr (D : Dom) (M : Measure Pt) (a : Index) (δ : ℝ) (u : Pt → ℝ)
    (hf : f =ᵐ[strip T] g) (S : ℝ≥0) (φ : ℝ → ℝ) :
    read D M T S (potential a δ f) u φ = read D M T S (potential a δ g) u φ := by
  unfold read observed rhs act
  rw [integral_congr_ae (show
    (fun p => weight 0 (potential a δ f) u p * test D 0 S φ p) =ᵐ[strip T]
    (fun p => weight 0 (potential a δ g) u p * test D 0 S φ p) from
      (weighted_congr a δ 0 u hf).mul EventuallyEq.rfl)]

/-- Actual L² equivalence with a strip-a.e. coefficient bound. -/
theorem physical_duhamel_ae [IsFiniteMeasure M] (hδ : 0 < δ) (hr : tail a δ * L ≤ r)
    (hL : 0 ≤ L) (hb : Measurable b) (hc : ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ b p ∧ b p ≤ L)
    (hm : Measurable u) (hu : MemLp u 2 (Clock.spaceTime T)) :
    Original (physical O) M T a δ b u ↔ Mild (physical O) M T r (potential a δ b) u := by
  obtain ⟨hm',hr',he⟩ := clipped (T := T) hL hb hc
  rw [← original_congr he,← mild_congr he]
  exact physical_duhamel hδ hr hm' hr' hm hu

theorem comparison_ae [IsFiniteMeasure M] [IsFiniteMeasure N]
    (hδ : 0 < δ) (hL : 0 ≤ L) (hb : Measurable b)
    (hc : ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ b p ∧ b p ≤ L)
    (hOP : spatialDomain O ⊆ spatialDomain P) (hMN : M ≤ N)
    (hm : Measurable u) (hn : Measurable v)
    (hu : MemLp u 2 (Clock.spaceTime T)) (hv : MemLp v 2 (Clock.spaceTime T))
    (h : Original (physical O) M T a δ b u) (h' : Original (physical P) N T a δ b v) :
    (∀ᵐ p ∂Clock.spaceTime T, 0 ≤ u p ∧ u p ≤ v p) ∧
      ∀ S ≤ T, ∀ φ : ℝ → ℝ, BTest φ → (∀ y, 0 ≤ φ y) →
        0 ≤ read (physical O) M T S (potential a δ b) u φ ∧
        read (physical O) M T S (potential a δ b) u φ ≤
          read (physical P) N T S (potential a δ b) v φ := by
  obtain ⟨hm',hr',he⟩ := clipped (T := T) hL hb hc
  have ho := comparison hδ hm' hr' hOP hMN hm hn hu hv
    ((original_congr he).mpr h) ((original_congr he).mpr h')
  refine ⟨ho.1,fun t ht ψ hψ hψ' => ?_⟩
  rw [← read_congr (physical O) M a δ u he t ψ,← read_congr (physical P) N a δ v he t ψ]
  exact ho.2 t ht ψ hψ hψ'

end Unified.Theory11.BandClosure.A2
end
