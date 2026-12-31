import Unified.Theory09.DriftOrder

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {W : Measure ℝ} [SFinite W] {b d : ℝ → ℝ}
    {N M : Measure Point} [SFinite N] [SFinite M] {f g : Point → ℝ} {a : Index}


def mixedPast (W : Measure ℝ) (a : Index) (N : Measure Point)
    (x : ℝ) (b : ℝ → ℝ) (f : Point → ℝ) (t : ℝ≥0) :=
  x + prefixHeat W b t + rawPast a N f t

def heatTerm (W : Measure ℝ) (Y : ℝ≥0 → ℝ) (d : ℝ → ℝ) :=
  ∫ s : ℝ, Y s.toNNReal * d s ∂W

def markTerm (a : Index) (N : Measure Point) (Y : ℝ≥0 → ℝ) (g : Point → ℝ) :=
  compensatedTotal a N (fun p => Y p.1 * g p)

theorem heat_split (x : ℝ) (hb : Integrable b W) (hd : Integrable d W)
    (hf : Integrable f N) (hi : Integrable f (intensity a))
    (hw : ∀ᵐ s ∂W, 0 ≤ s) :
    Integrable (fun s : ℝ => mixedPast W a N x b f s.toNNReal * d s) W ∧
    heatTerm W (mixedPast W a N x b f) d = x * (∫ s, d s ∂W) +
      (∫ s, prefixHeat W b s * d s ∂W) + ∫ s : ℝ, rawPast a N f s.toNNReal * d s ∂W := by
  have h₁ := (drift_order measurable_id hb hd).1
  have h₂ := (drift_compensated hd hf hi).1
  have e : (fun s : ℝ => mixedPast W a N x b f s.toNNReal * d s) =ᵐ[W]
      fun s : ℝ => x*d s + prefixHeat W b s*d s + rawPast a N f s.toNNReal*d s := by
    filter_upwards [hw] with s hs
    rw [mixedPast,add_mul,add_mul,Real.coe_toNNReal _ hs]
  refine ⟨(((hd.const_mul x).add h₁).add h₂).congr e.symm,?_⟩
  rw [heatTerm,integral_congr_ae e]
  exact (integral_add ((hd.const_mul x).add h₁) h₂).trans (congrArg (· + _)
    ((integral_add (hd.const_mul x) h₁).trans (congrArg (· + _) (integral_const_mul x d))))

theorem mark_split_aux (x : ℝ) (hb : Integrable b W) (hf : Integrable f N)
    (hi : Integrable f (intensity a)) (hg : Integrable g M) :
    Integrable (fun p : Point => mixedPast W a N x b f p.1 * g p) M ∧
    (∫ p : Point, mixedPast W a N x b f p.1 * g p ∂M) =
      x * (∫ p, g p ∂M) + (∫ p : Point, prefixHeat W b p.1 * g p ∂M) +
      ∫ p, pastProduct a N f g p ∂M := by
  have h₁ := (drift_marks hb hg).1
  have h₂ := past_integrable hf hi hg
  simp only [mixedPast,add_mul]
  refine ⟨((hg.const_mul x).add h₁).add h₂,?_⟩
  exact (integral_add ((hg.const_mul x).add h₁) h₂).trans (congrArg (· + _)
    ((integral_add (hg.const_mul x) h₁).trans (congrArg (· + _) (integral_const_mul x g))))

theorem mark_split (x : ℝ) (hb : Integrable b W) (hf : Integrable f N)
    (hi : Integrable f (intensity a)) (hg : Integrable g N) (hj : Integrable g (intensity a)) :
    markTerm a N (mixedPast W a N x b f) g = x * compensatedTotal a N g +
      compensatedTotal a N (fun p => prefixHeat W b p.1 * g p) +
      compensatedTotal a N (pastProduct a N f g) := by
  unfold markTerm compensatedTotal
  rw [(mark_split_aux x hb hf hi hg).2,(mark_split_aux x hb hf hi hj).2]
  ring

theorem mixed_product [NullSingletonClass W] (x y : ℝ) (hw : ∀ᵐ s ∂W, 0 ≤ s)
    (hs : simpleTimes N) (hb : Integrable b W) (hd : Integrable d W)
    (hf : Integrable f N) (hi : Integrable f (intensity a))
    (hg : Integrable g N) (hj : Integrable g (intensity a))
    (hp : Integrable (fun p => f p * g p) N) :
    let Y := mixedPast W a N x b f
    let Z := mixedPast W a N y d g
    (x + (∫ s, b s ∂W) + compensatedTotal a N f) *
      (y + (∫ s, d s ∂W) + compensatedTotal a N g) - x*y =
      heatTerm W Y d + heatTerm W Z b + markTerm a N Y g + markTerm a N Z f +
      compensatedTotal a N (fun p => f p * g p) + ∫ p, f p * g p ∂intensity a := by
  dsimp only
  rw [(heat_split x hb hd hf hi hw).2,(heat_split y hd hb hg hj hw).2,
    mark_split x hb hf hi hg hj,mark_split y hd hg hj hf hi]
  linear_combination drift_pair hb hd + (drift_compensated hb hg hj).2 +
    (drift_compensated hd hf hi).2 + raw_product hs hf hi hg hj hp

end Unified.Theory09
