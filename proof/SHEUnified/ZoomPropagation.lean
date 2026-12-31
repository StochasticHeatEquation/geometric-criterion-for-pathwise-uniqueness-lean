import Unified.Local17.Realization

/-! Uniform access on compact intervals below an accessible scale.
No regularity of the target set is needed for the composition estimate. -/
open MeasureTheory ProbabilityTheory Set Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal ContDiff

namespace SHEUnified.ZoomAccess

universe v

private theorem lower_comp (P Q : Kernel FM FM) (μ : FM) (S T : Set FM)
    {p q : ℝ} (hq : 0 < q) (hpS : ENNReal.ofReal p ≤ P μ S)
    (hqT : ∀ ν ∈ S, ENNReal.ofReal q ≤ Q ν T) :
    ENNReal.ofReal (q*p) ≤ (Q ∘ₖ P) μ T := by
  let U := toMeasurable ((Q ∘ₖ P) μ) T
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  let B := {ν | ENNReal.ofReal q ≤ Q ν U}
  have mB : MeasurableSet B := measurableSet_le measurable_const (Q.measurable_coe hU)
  have sub : S ⊆ B := fun ν hν =>
    (hqT ν hν).trans (measure_mono (subset_toMeasurable _ _))
  rw [← measure_toMeasurable (μ := (Q ∘ₖ P) μ) T, Kernel.comp_apply' _ _ _ hU,
    ENNReal.ofReal_mul hq.le]
  calc
    _ ≤ ENNReal.ofReal q * P μ B := mul_le_mul_right (hpS.trans (measure_mono sub)) _
    _ = ∫⁻ ν, B.indicator (fun _ => ENNReal.ofReal q) ν ∂P μ := by
      rw [lintegral_indicator mB, setLIntegral_const]
    _ ≤ _ := by
      apply lintegral_mono
      intro ν
      by_cases hν : ν ∈ B
      · rw [indicator_of_mem hν]
        exact hν
      · rw [indicator_of_notMem hν]
        exact bot_le

private theorem hit_nonempty {P : Measure FM} {S : Set FM} {p : ℝ}
    (hp : 0 < p) (h : ENNReal.ofReal p ≤ P S) : S.Nonempty := by
  by_contra n
  rw [not_nonempty_iff_eq_empty.mp n, measure_empty] at h
  exact (ENNReal.ofReal_pos.mpr hp).not_ge h

private theorem short_product {K : Law} {k a b : ℝ} (sem : scaleLaw K k)
    (ha : a ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1)
    (A : shortHits K k a) (B : shortHits K k b) : shortHits K k (a*b) := by
  intro L hl ne
  obtain ⟨M,p,hm,hp,f⟩ := A L hl ne
  obtain ⟨μ₀,h₀⟩ := ne
  obtain ⟨N,q,hn,hq,g⟩ := B M hm (hit_nonempty hp (f a ⟨le_rfl,ha.2⟩ μ₀ h₀))
  refine ⟨N,q*p,hn,mul_pos hq hp,fun s hs μ hμ => ?_⟩
  let u := max a s
  have au : a ≤ u := le_max_left _ _
  have up := ha.1.trans_le au
  have u1 : u ≤ 1 := max_le ha.2 hs.2
  have bv : b ≤ s/u := by
    rw [le_div_iff₀ up, mul_comm, show u = max a s from rfl, max_mul_of_nonneg _ _ hb.1.le]
    exact max_le hs.1 (mul_le_of_le_one_right ((mul_pos ha.1 hb.1).le.trans hs.1) hb.2)
  have v1 : s/u ≤ 1 := (div_le_one up).mpr (le_max_right _ _)
  have eq := sem u ⟨up,u1⟩ (s/u) ⟨hb.1.trans_le bv,v1⟩
  rw [mul_div_cancel₀ _ up.ne'] at eq
  rw [← eq]
  exact lower_comp _ _ μ (region M) _ hq (f u ⟨au,u1⟩ μ hμ) (g (s/u) ⟨bv,v1⟩)

theorem allShortWindows {K : Law} {k b : ℝ} (sem : scaleLaw K k)
    (hb : b ∈ Ioo (0:ℝ) 1) (hit : shortHits K k b) {a : ℝ} (ha : 0 < a) :
    shortHits K k a := by
  have iter (n : ℕ) : shortHits K k (b^(n+1)) := by
    induction n with
    | zero => simpa using hit
    | succ n ih =>
      rw [pow_succ]
      exact short_product sem ⟨pow_pos hb.1 _, pow_le_one₀ hb.1.le hb.2.le⟩
        ⟨hb.1,hb.2.le⟩ ih hit
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha hb.2
  have lo : b^(n+1) ≤ a := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_pos hb.1 n).le hb.2.le).trans hn.le
  intro L hl ne
  obtain ⟨M,p,hm,hp,f⟩ := iter n L hl ne
  exact ⟨M,p,hm,hp,fun s hs => f s ⟨lo.trans hs.1,hs.2⟩⟩

theorem full_preimage (K : Law) (k : ℝ) {s : ℝ} (hs : 0 < s) (μ : FM) (T : Set FM) :
    full K k s μ T = K (1-s).toNNReal μ (focus s k 0 ⁻¹' T) := by
  let e : FM ≃ᵐ FM :=
    { toFun := focus s k 0
      invFun := focus s⁻¹ k 0
      left_inv := fun ν => by
        rw [focus_mul (inv_pos.mpr hs) hs, mul_inv_cancel₀ hs.ne', focus_one]
      right_inv := fun ν => by
        rw [focus_mul hs (inv_pos.mpr hs), inv_mul_cancel₀ hs.ne', focus_one]
      measurable_toFun := focus_meas _ _ _
      measurable_invFun := focus_meas _ _ _ }
  rw [full, Kernel.map_apply _ (focus_meas _ _ _)]
  exact e.measurableEmbedding.map_apply _ _

theorem compactAccess {K : Law} {k a b : ℝ} (sem : scaleLaw K k)
    (ha : 0 < a) (hb : b ∈ Ioc (0:ℝ) 1) (hab : a ≤ b)
    (hit : shortHits K k (a/b)) (access : zoomAccess K k b)
    (L : ℝ) (hl : 0 < L) (ne : (box Y Z L).Nonempty) (π : State)
    (m : ℕ) (g : Fin m → ℝ → ℝ) (cg : ∀ i, ContDiff ℝ ∞ (g i))
    (sg : ∀ i, HasCompactSupport (g i)) (δ : ℝ) (hd : 0 < δ) :
    ∃ p : ℝ, 0 < p ∧ ∀ c ∈ Icc a b, ∀ μ ∈ box Y Z L, ENNReal.ofReal p ≤
      K (1-c).toNNReal μ.val (focus c k 0 ⁻¹' neighborhood g π δ) := by
  obtain ⟨μ₀,h₀⟩ := ne
  obtain ⟨M,p,hm,hp,f⟩ := hit L hl ⟨μ₀.val,h₀.2,h₀.1⟩
  have nz (ν : FM) (h : ν ∈ region M) : ν ≠ 0 := by
    intro e
    have w := h.1
    rw [e,Unified.Local17.Physical.moment_zero] at w
    exact (inv_pos.mpr hm).not_ge w
  obtain ⟨ν₀,v₀⟩ := hit_nonempty hp (f 1 ⟨(div_le_one hb.1).mpr hab,le_rfl⟩
    μ₀.val ⟨h₀.2,h₀.1⟩)
  obtain ⟨q,hq,t⟩ := access M hm ⟨⟨ν₀,nz ν₀ v₀⟩,v₀.2,v₀.1⟩ π m g cg sg δ hd
  refine ⟨q*p,mul_pos hq hp,fun c hc μ hμ => ?_⟩
  have cp := ha.trans_le hc.1
  have uv : c/b ∈ Icc (a/b) 1 :=
    ⟨div_le_div_of_nonneg_right hc.1 hb.1.le,(div_le_one hb.1).mpr hc.2⟩
  have eq := sem (c/b) ⟨div_pos cp hb.1,uv.2⟩ b hb
  rw [div_mul_cancel₀ _ hb.1.ne'] at eq
  rw [← full_preimage K k cp, ← eq]
  refine lower_comp _ _ _ (region M) _ hq (f (c/b) uv μ.val ⟨hμ.2,hμ.1⟩) ?_
  intro ν hν
  rw [full_preimage K k hb.1]
  exact t ⟨ν,nz ν hν⟩ ⟨hν.2,hν.1⟩

theorem accessBelow {K : Law} {k b c : ℝ} (sem : scaleLaw K k)
    (hb : b ∈ Ioo (0:ℝ) 1) (hit : shortHits K k b) (access : zoomAccess K k b)
    (hc : 0 < c) (hcb : c ≤ b) : zoomAccess K k c := by
  intro L hl ne π m g cg sg δ hd
  obtain ⟨p,hp,h⟩ := compactAccess sem hc ⟨hb.1,hb.2.le⟩ hcb
    (allShortWindows sem hb hit (div_pos hc hb.1)) access L hl ne π m g cg sg δ hd
  exact ⟨p,hp,h c ⟨le_rfl,hcb⟩⟩

theorem accessCofinal {K : Law} {k d : ℝ} (sem : scaleLaw K k) (hd : d ≤ 1)
    (given : ∀ c : ℝ, 0 < c → c < d → ∃ b ∈ Ico c d, shortHits K k b ∧ zoomAccess K k b)
    {c : ℝ} (hc : 0 < c) (hu : c < d) : zoomAccess K k c := by
  obtain ⟨b,hb,hit,acc⟩ := given c hc hu
  exact accessBelow sem ⟨hc.trans_le hb.1,hb.2.trans_le hd⟩ hit acc hc hb.1

theorem scaleFromLaw {K : Law} {α γ k : ℝ} (actual : actualLaw.{v} K α γ)
    (scale : scaling K k) : scaleLaw K k := by
  obtain ⟨starts,unit,_⟩ := actual_states actual
  exact scale_law scale (state_interface starts (fun μ => (unit μ).2.1) scale).2.2.1

theorem actualCompactAccess {K : Law} {α γ k a b : ℝ} (actual : actualLaw.{v} K α γ)
    (scale : scaling K k) (ha : 0 < a) (hb : b ∈ Ioo (0:ℝ) 1) (hab : a ≤ b)
    (access : zoomAccess K k b)
    (L : ℝ) (hl : 0 < L) (ne : (box Y Z L).Nonempty) (π : State)
    (m : ℕ) (g : Fin m → ℝ → ℝ) (cg : ∀ i, ContDiff ℝ ∞ (g i))
    (sg : ∀ i, HasCompactSupport (g i)) (δ : ℝ) (hd : 0 < δ) :
    ∃ p : ℝ, 0 < p ∧ ∀ c ∈ Icc a b, ∀ μ ∈ box Y Z L, ENNReal.ofReal p ≤
      K (1-c).toNNReal μ.val (focus c k 0 ⁻¹' neighborhood g π δ) := by
  have sem := scaleFromLaw actual scale
  have hit := short_hits_of_access (actual_states actual).1 sem hb access
  exact compactAccess sem ha ⟨hb.1,hb.2.le⟩ hab
    (allShortWindows sem hb hit (div_pos ha hb.1)) access L hl ne π m g cg sg δ hd

theorem actualAccessBelow {K : Law} {α γ k b c : ℝ} (actual : actualLaw.{v} K α γ)
    (scale : scaling K k) (hb : b ∈ Ioo (0:ℝ) 1) (access : zoomAccess K k b)
    (hc : 0 < c) (hcb : c ≤ b) : zoomAccess K k c := by
  have sem := scaleFromLaw actual scale
  exact accessBelow sem hb (short_hits_of_access (actual_states actual).1 sem hb access)
    access hc hcb

theorem actualAccessCofinal {K : Law} {α γ k : ℝ} (actual : actualLaw.{v} K α γ)
    (scale : scaling K k)
    (given : ∀ c : ℝ, 0 < c → c < 1/16 → ∃ b ∈ Ico c (1/16), zoomAccess K k b)
    {c : ℝ} (hc : 0 < c) (hu : c < 1/16) : zoomAccess K k c := by
  obtain ⟨b,hb,acc⟩ := given c hc hu
  exact actualAccessBelow actual scale ⟨hc.trans_le hb.1,hb.2.trans (by norm_num)⟩ acc hc hb.1

end SHEUnified.ZoomAccess
