import Unified.Theory07.CountableMax

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

variable {D : Set ℝ≥0} {ε : ℝ} {M n : ℕ}

def regularOn (D : Set ℝ≥0) (f : ℝ≥0 → ℝ) :=
  ∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ s ∈ D, ∀ t ∈ D, s < M → t < M → dist s t < δ → dist (f s) (f t) < ε

theorem mesh_cover {s t : ℝ≥0} (hn : 0 < n) (hs : s < M) (hst : s ≤ t)
    (hd : dist s t < 1/(n:ℝ)) :
    ∃ k ∈ Finset.range (M*n), (k/n : ℝ≥0) ≤ s ∧ t ≤ (k/n : ℝ≥0) + 2/n := by
  let k : ℕ := ⌊s * (n : ℝ≥0)⌋₊
  have hn' : 0 < (n : ℝ≥0) := by positivity
  have hk : (k : ℝ≥0) ≤ s * n := Nat.floor_le (by positivity)
  have hk' : s * (n : ℝ≥0) < k + 1 := Nat.lt_floor_add_one _
  have he : (k : ℝ≥0) < (M : ℝ≥0)*n := hk.trans_lt (mul_lt_mul_of_pos_right hs hn')
  refine ⟨k,Finset.mem_range.mpr (by exact_mod_cast he),(div_le_iff₀ hn').mpr hk,?_⟩
  rw [← add_div,le_div_iff₀ hn']
  rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show (s:ℝ) ≤ t from hst)),
    lt_div_iff₀ (by positivity : 0 < (n:ℝ))] at hd
  have he' : (s:ℝ) * n < (k:ℝ) + 1 := by exact_mod_cast hk'
  have ht : (t:ℝ) * n ≤ (k:ℝ) + 2 := by linarith
  exact_mod_cast ht

omit [MeasurableSpace Ω] in
theorem mesh_control {ω : Ω} (h : ω ∉ meshBad W D a M n)
    (hn : 0 < n) {s t : ℝ≥0} (hs : s ∈ D) (ht : t ∈ D)
    (hs' : s < M) (ht' : t < M) (hd : dist s t < 1/(n:ℝ)) :
    dist (W s ω) (W t ω) ≤ 2*a := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this ht hs ht' hs' (by rwa [dist_comm]) (le_of_not_ge hst)
  obtain ⟨k,hk,hl,hu⟩ := mesh_cover hn hs' hst hd
  let b := (k/n : ℝ≥0)
  have hb (z : ℝ≥0) (hz : z ∈ D) (hzl : b ≤ z) (hzu : z ≤ b + 2/n) :
      dist (W z ω) (W b ω) ≤ a := by
    rw [Real.dist_eq]
    exact le_of_not_gt fun he => h (mem_iUnion₂.mpr ⟨k,hk,z,hz,hzl,hzu,he⟩)
  have h1 := hb s hs hl (hst.trans hu)
  have h2 := hb t ht (hl.trans hst) hu
  linarith only [h1,h2,dist_triangle_right (W s ω) (W t ω) (W b ω)]

theorem regular_ae (h : IsPreBrownianReal W P) (hD : D.Countable) :
    ∀ᵐ ω ∂P, regularOn D (fun t => W t ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ M k : ℕ, ∃ n : ℕ, 0 < n ∧
      ω ∉ meshBad W D (1 / ((k:ℝ) + 1)) M n :=
    ae_all_iff.mpr fun M => ae_all_iff.mpr fun k => good_mesh_ae h hD (by positivity) M
  filter_upwards [hall] with ω hw M ε he
  obtain ⟨k,hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (half_pos he))).exists
  obtain ⟨n,hn,hm⟩ := hw M k
  refine ⟨1/(n:ℝ),by positivity,?_⟩
  intro s hs t ht hs' ht' hd
  refine (mesh_control hm hn hs ht hs' ht' hd).trans_lt ?_
  change 1 / ((k:ℝ) + 1) < ε/2 at hk
  linarith

theorem regular_tendsto {f : ℝ≥0 → ℝ} (h : regularOn (insert t D) f) :
    Tendsto (fun x : D => f x) (comap Subtype.val (𝓝 t)) (𝓝 (f t)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hf⟩ := h M ε he
  have ht : Tendsto (Subtype.val : D → ℝ≥0) (comap Subtype.val (𝓝 t)) (𝓝 t) :=
    tendsto_comap
  filter_upwards [ht.eventually (gt_mem_nhds hM),ht.eventually (Metric.ball_mem_nhds _ hδ)]
    with s hs hd
  exact hf _ (mem_insert_of_mem _ s.property) t (mem_insert _ _) hs hM hd

theorem regular_extension {f : ℝ≥0 → ℝ} (hd : Dense D) (h : regularOn D f) :
    Continuous (hd.extend fun x : D => f x) := by
  refine hd.continuous_extend fun t => CompleteSpace.complete ?_
  obtain ⟨M,hM⟩ := exists_nat_gt t
  have := hd.isDenseInducing_val.comap_nhds_neBot t
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨δ,hδ,hf⟩ := h M ε he
  let S := {s : D | s.val < M ∧ dist s.val t < δ/2}
  have hs : S ∈ comap Subtype.val (𝓝 t) :=
    preimage_mem_comap ((gt_mem_nhds hM).and (Metric.ball_mem_nhds t (half_pos hδ)))
  refine ⟨(fun s : D => f s) '' S,image_mem_map hs,?_⟩
  rintro _ ⟨s,hs',rfl⟩ _ ⟨z,hz,rfl⟩
  refine hf _ s.property _ z.property hs'.1 hz.1 ?_
  exact (dist_triangle_right s.val z.val t).trans_lt
    ((add_lt_add hs'.2 hz.2).trans_eq (add_halves δ))

#print axioms mesh_cover
#print axioms mesh_control
#print axioms regular_ae
#print axioms regular_tendsto
#print axioms regular_extension
end Unified.Theory07.Killing
