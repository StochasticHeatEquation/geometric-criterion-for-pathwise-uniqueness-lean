import Unified.Theory06.VagueNorm
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences

noncomputable section
open Filter Set Topology BoundedContinuousFunction
namespace Unified.Theory06.Vague

variable {A X : Type*} [MetricSpace X]

/-- A common modulus is only required on the original dense states. -/
def modulus (d : A → X) (u : ℕ → A → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ a b, dist (d a) (d b) < δ →
    ∀ n, dist (u n a) (u n b) < ε

theorem approx_dense {d : A → X} (hd : DenseRange d) (x : X) :
    ∃ p : ℕ → A, Tendsto (d ∘ p) atTop (𝓝 x) := by
  obtain ⟨s,hs,t⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose p hp using hs
  exact ⟨p, by rwa [show d ∘ p = s from funext hp]⟩

theorem extend_dense {d : A → X} (hd : DenseRange d) {u : ℕ → A → ℝ}
    (hu : modulus d u) :
    ∃ g : ℕ → X → ℝ, (∀ n a, g n (d a) = u n a) ∧ Equicontinuous g := by
  choose p hp using approx_dense hd
  have t (n : ℕ) (x : X) : ∃ l, Tendsto (u n ∘ p x) atTop (𝓝 l) := by
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨δ,hδ,m⟩ := hu ε he
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hp x).cauchySeq δ hδ
    exact ⟨N,fun j hj k hk => m _ _ (hN j hj k hk) n⟩
  choose g hg using t
  refine ⟨g,fun n a => tendsto_nhds_unique (hg n (d a)) ?_,fun x =>
    Metric.equicontinuousAt_iff.mpr fun ε he => ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨δ,hδ,m⟩ := hu ε he
    exact (Metric.tendsto_nhds.mp (hp (d a)) δ hδ).mono fun k h => m _ _ h n
  · obtain ⟨δ,hδ,m⟩ := hu (ε/2) (half_pos he)
    refine ⟨δ,hδ,fun y hy n => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    apply le_of_tendsto ((hg n x).dist (hg n y))
    rw [dist_comm] at hy
    exact (((hp x).dist (hp y)).eventually (gt_mem_nhds hy)).mono fun k h => (m _ _ h n).le

theorem extension_bound {d : A → X} (hd : DenseRange d) {g : X → ℝ}
    (c : Continuous g) {B : ℝ} (h : ∀ a, |g (d a)| ≤ B) (x : X) : |g x| ≤ B := by
  obtain ⟨p,t⟩ := approx_dense hd x
  exact le_of_tendsto ((c.tendsto x).comp t).abs (Eventually.of_forall fun k => h (p k))

theorem ascoli_dense [CompactSpace X] {d : A → X} (hd : DenseRange d)
    {u : ℕ → A → ℝ} (hu : modulus d u) {B : ℝ} (b : ∀ n a, |u n a| ≤ B) :
    ∃ g : ℕ → X →ᵇ ℝ, (∀ n a, g n (d a) = u n a) ∧ IsCompact (closure (range g)) := by
  obtain ⟨v,hv,e⟩ := extend_dense hd hu
  let g : ℕ → X →ᵇ ℝ := fun n => mkOfCompact ⟨v n,e.continuous n⟩
  refine ⟨g,hv,arzela_ascoli (Icc (-B) B) isCompact_Icc _ ?_ ?_⟩
  · rintro _ x ⟨n,rfl⟩
    exact abs_le.mp (extension_bound hd (e.continuous n)
      (fun a => by rw [hv]; exact b n a) x)
  · refine fun x => Metric.equicontinuousAt_iff.mpr fun ε he => ?_
    obtain ⟨δ,hδ,m⟩ := Metric.equicontinuousAt_iff.mp (e x) ε he
    refine ⟨δ,hδ,fun y hy f => ?_⟩
    obtain ⟨n,hn⟩ := f.property
    change dist (f.val x) (f.val y) < ε
    rw [← hn]
    exact m y hy n

/-- Compactness in a countable product gives a single strictly increasing sequence. -/
theorem simultaneous {S : ℕ → Type*} [∀ k, MetricSpace (S k)]
    (g : ∀ k, ℕ → S k →ᵇ ℝ) (h : ∀ k, IsCompact (closure (range (g k)))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l : ∀ k, S k →ᵇ ℝ,
      ∀ k, TendstoUniformly (fun n => ⇑(g k (φ n))) (l k) atTop := by
  let seq (n : ℕ) (k : ℕ) := g k n
  obtain ⟨l,_,φ,m,t⟩ := (isCompact_univ_pi h).tendsto_subseq
    (x := seq) (fun n k _ => subset_closure (mem_range_self n))
  refine ⟨φ,m,l,fun k => Metric.tendstoUniformly_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp t k) ε he] with n hn x
  exact (dist_coe_le_dist x).trans_lt ((dist_comm _ _).trans_lt hn)

end Unified.Theory06.Vague
