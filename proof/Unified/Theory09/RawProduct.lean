import Unified.Theory09.TimeOrder

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {N M : Measure Point} [SFinite N] [SFinite M] {f g : Point → ℝ} {a : Index}

def compensatedTotal (a : Index) (N : Measure Point) (f : Point → ℝ) :=
  (∫ p, f p ∂N) - ∫ p, f p ∂intensity a

def rawPast (a : Index) (N : Measure Point) (f : Point → ℝ) (t : ℝ≥0) :=
  earlier N f t - earlier (intensity a) f t

def pastProduct (a : Index) (N : Measure Point) (f g : Point → ℝ) (p : Point) :=
  rawPast a N f p.1 * g p

omit [SFinite N] in
theorem rawPast_limit (hf : Integrable f N) (hi : Integrable f (intensity a)) (t : ℝ≥0) :
    Tendsto (raw a N f) (𝓝[<] t) (𝓝 (rawPast a N f t)) :=
  (earlier_left hf t).sub (earlier_left hi t)

omit [SFinite N] in
theorem raw_jump_ae (hs : simpleTimes N) (hf : Integrable f N) (hi : Integrable f (intensity a)) :
    ∀ᵐ p ∂N, raw a N f p.1 - rawPast a N f p.1 = f p := by
  filter_upwards [simple_jump hs hf] with p hp
  change throughTime N f p.1 - throughTime (intensity a) f p.1 - _ = _
  rw [hp,through_intensity hi,rawPast]
  ring

theorem past_integrable (hf : Integrable f N) (hi : Integrable f (intensity a))
    (hg : Integrable g M) : Integrable (pastProduct a N f g) M := by
  have he : pastProduct a N f g = (fun p : Point => earlier N f p.1 * g p) -
      (fun p : Point => earlier (intensity a) f p.1 * g p) := by
    funext p
    exact sub_mul _ _ _
  rw [he]
  exact (time_order hg hf).2.1.sub (time_order hg hi).2.1

theorem ordered_marks (hs : simpleTimes N) (hf : Integrable f N) (hg : Integrable g N)
    (hp : Integrable (fun p => f p * g p) N) :
    (∫ p, f p ∂N) * (∫ q, g q ∂N) =
      (∫ q : Point, earlier N f q.1 * g q ∂N) +
      (∫ p : Point, earlier N g p.1 * f p ∂N) + ∫ p, f p * g p ∂N := by
  rw [(time_order hf hg).2.2,add_right_comm (∫ p : Point, earlier N f p.1 * g p ∂N),
    ← integral_add (time_order hg hf).2.1 hp]
  congr 1
  apply integral_congr_ae
  filter_upwards [simple_jump hs hf] with p h
  rw [h,add_mul]

theorem ordered_intensity (hi : Integrable f (intensity a)) (hg : Integrable g M) :
    (∫ p, f p ∂intensity a) * (∫ q, g q ∂M) =
      (∫ q : Point, earlier (intensity a) f q.1 * g q ∂M) +
      (∫ p : Point, earlier M g p.1 * f p ∂intensity a) := by
  simp_rw [(time_order hi hg).2.2,through_intensity hi]

theorem pastProduct_integral (hf : Integrable f N) (hi : Integrable f (intensity a))
    (hg : Integrable g M) :
    (∫ p, pastProduct a N f g p ∂M) = (∫ p : Point, earlier N f p.1 * g p ∂M) -
      ∫ p : Point, earlier (intensity a) f p.1 * g p ∂M := by
  simp only [pastProduct,rawPast,sub_mul]
  exact integral_sub (time_order hg hf).2.1 (time_order hg hi).2.1

/-- Signed product formula on a finite-variation window. The simultaneous
jump term is split into its compensated sum and intensity integral. -/
theorem raw_product (hs : simpleTimes N)
    (hf : Integrable f N) (hi : Integrable f (intensity a))
    (hg : Integrable g N) (hj : Integrable g (intensity a))
    (hp : Integrable (fun p => f p * g p) N) :
    compensatedTotal a N f * compensatedTotal a N g =
      compensatedTotal a N (pastProduct a N f g) + compensatedTotal a N (pastProduct a N g f) +
      compensatedTotal a N (fun p => f p * g p) + ∫ p, f p * g p ∂intensity a := by
  unfold compensatedTotal
  rw [sub_mul,mul_sub,mul_sub,ordered_marks hs hf hg hp,
    mul_comm (∫ p, f p ∂N) (∫ q, g q ∂intensity a),ordered_intensity hj hf,
    ordered_intensity hi hg,ordered_intensity hi hj,pastProduct_integral hf hi hg,
    pastProduct_integral hf hi hj,pastProduct_integral hg hj hf,pastProduct_integral hg hj hi]
  ring

end Unified.Theory09
