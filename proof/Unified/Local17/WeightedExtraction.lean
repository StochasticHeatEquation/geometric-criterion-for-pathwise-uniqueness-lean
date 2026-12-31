import Unified.Local17.NormalizedResolventBounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
The extraction and tail argument of weighted-vague-compactness, 25b7dffd.
X j represents the compact vague closure in locally finite measures on
Y ≤ j. We take the compact spaces and equicontinuous extensions as inputs;
no compactness of the space of *finite* measures is presumed. We prove
simultaneous uniform extraction on every X j and convergence in the
weighted norm on all nonzero states.
-/

open Set Filter
open scoped Topology BoundedContinuousFunction

noncomputable section
namespace Unified.Local17

variable {E : Type*} {Y Z : E → ℝ} {f : ℕ → E → ℝ}

theorem weighted_extraction
    (hy : ∀ x, 0 < Y x) (hz : ∀ x, 0 ≤ Z x) (hyz : ∀ x, Z x ≤ Real.sqrt 128 * Y x)
    (tail : RelativeDecay Y Z (fun n x => |f n x|))
    {X : ℕ → Type*} [∀ j, TopologicalSpace (X j)] [∀ j, CompactSpace (X j)]
    (emb : ∀ j : ℕ, {x // Y x ≤ j} → X j)
    (U : ∀ j : ℕ, ℕ → X j →ᵇ ℝ)
    (ext : ∀ j n x h, U j n (emb j ⟨x, h⟩) = f n x)
    (bd : ∀ j, ∃ B : ℝ, ∀ n x, |U j n x| ≤ B)
    (eqc : ∀ j, Equicontinuous (fun g : range (U j) => (g.val : X j → ℝ))) :
    ∃ (φ : ℕ → ℕ) (F : E → ℝ) (G : ∀ j, X j →ᵇ ℝ), StrictMono φ ∧
      (∀ j, Tendsto (fun n => U j (φ n)) atTop (𝓝 (G j))) ∧
      (∀ j x h, G j (emb j ⟨x, h⟩) = F x) ∧
      WeightedLimit (mainWeight Y Z) (fun n => f (φ n)) F := by
  have comp (j) : IsCompact (closure (range (U j))) := by
    obtain ⟨B, hb⟩ := bd j
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc _
      ?_ (eqc j)
    rintro _ x ⟨n, rfl⟩
    exact abs_le.mp (hb n x)
  have cp := isCompact_univ_pi comp
  obtain ⟨G, _, φ, hφ, lim⟩ := cp.tendsto_subseq
    (x := fun n j => U j n) (fun n j _ => subset_closure (mem_range_self n))
  have tl (j) : Tendsto (fun n => U j (φ n)) atTop (𝓝 (G j)) :=
    tendsto_pi_nhds.mp lim j
  have pt (j : ℕ) (x : E) (h : Y x ≤ j) :
      Tendsto (fun n => f (φ n) x) atTop (𝓝 (G j (emb j ⟨x,h⟩))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp (tl j) ε he] with n hn
    rw [← ext j (φ n) x h]
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist _) hn
  choose j hj using (fun x => exists_nat_ge (Y x))
  let F := fun x => G (j x) (emb (j x) ⟨x, hj x⟩)
  have tp (x) : Tendsto (fun n => f (φ n) x) atTop (𝓝 (F x)) := pt _ _ (hj x)
  have ex (k x h) : G k (emb k ⟨x,h⟩) = F x := tendsto_nhds_unique (pt k x h) (tp x)
  refine ⟨φ, F, G, hφ, tl, ex, ?_⟩
  intro ε he
  obtain ⟨L, hl, outside⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (tail (ε/2) (half_pos he))).exists
  obtain ⟨k, hk⟩ := exists_nat_ge L
  obtain ⟨c, hc, low⟩ := weight_box_lower hy hz hyz hl
    (by norm_num : (0 : ℝ) ≤ 1/4) 8
  filter_upwards [Metric.tendsto_nhds.mp (tl k) (ε*c) (mul_pos he hc)] with n hn
  intro x
  by_cases hx : x ∈ box Y Z L
  · have h := hx.1.trans hk
    rw [← Real.dist_eq, ← ext k (φ n) x h, ← ex k x h]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans
      (hn.le.trans (mul_le_mul_of_nonneg_left (low x hx) he.le))
  · have up : |F x| ≤ ε/2 * mainWeight Y Z x :=
      le_of_tendsto (tp x).abs (.of_forall fun i => outside (φ i) x hx)
    exact (abs_sub _ _).trans ((add_le_add (outside (φ n) x hx) up).trans_eq (by ring))

end Unified.Local17
