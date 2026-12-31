import Unified.Theory11.Energy

noncomputable section
open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {K : ℝ≥0} {c : ℝ}
    {s t T : ℝ≥0} {x y : ℝ≥0 → State D}

def force (P : Model D) (c : ℝ) (x y : ℝ≥0 → State D) (r : WithTop ℝ≥0)
    (i : ↥D) (u : ℝ≥0) : ℝ :=
  if ↑u ≤ r then drift P c (x u) i - drift P c (y u) i else 0

lemma drift_step (hk : LipschitzWith K (drift P c)) {u : ℝ≥0} (hs : s ≤ u) (hu : u ≤ t)
    (r : WithTop ℝ≥0) (i : ↥D) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ v ≤ t, dist (x v) (y v) ^ 2 ≤ R) :
    (∫ v in Ioc s u, force P c x y r i v ∂clock)^2 ≤
      ((K : ℝ) * ((t:ℝ) - s))^2 * R := by
  have hle : (s:ℝ) ≤ u := hs
  have hlt : (u:ℝ) ≤ t := hu
  have hb : ‖∫ v in Ioc s u, force P c x y r i v ∂clock‖ ≤
      ((K:ℝ) * Real.sqrt R) * clock.real (Ioc s u) := by
    apply norm_setIntegral_le_of_norm_le_const (by rw [clock_Ioc hs]; finiteness)
    intro v hv
    unfold force
    split
    · rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (dist_le_pi_dist _ _ i).trans ((hk.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (h v (hv.2.trans hu))) K.val_nonneg))
    · rw [norm_zero]; positivity
  rw [Measure.real, clock_Ioc hs, ENNReal.toReal_ofReal (sub_nonneg.mpr hle), Real.norm_eq_abs] at hb
  have h' := hb.trans (mul_le_mul_of_nonneg_left (show (u:ℝ) - s ≤ (t:ℝ) - (s:ℝ) by linarith) (by positivity))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hr] at hsq
  exact hsq.trans_eq (by ring)

/-- Pathwise absorption uses only bounded paths, not a bound on their expected supremum. -/
theorem path_absorb (hk : LipschitzWith K (drift P c)) (_hs : s ≤ t)
    (small : 3 * ((K:ℝ) * ((t:ℝ) - s))^2 ≤ 1/2)
    (bounded : BddAbove ((fun v => dist (x v) (y v)^2) '' Iic t))
    (r : WithTop ℝ≥0) {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hprev : ∀ u ≤ s, dist (x u) (y u)^2 ≤ A)
    (eq : ∀ i, ∀ u ∈ Icc s t,
      (x u i - y u i - (x s i - y s i) -
        (∫ v in Ioc s u, force P c x y r i v ∂clock))^2 ≤ B) :
    ∀ u ≤ t, dist (x u) (y u)^2 ≤ 6 * (A+B) := by
  let J := (fun v => dist (x v) (y v)^2) '' Iic t
  let R := sSup J
  have h (v) (hv : v ≤ t) : dist (x v) (y v)^2 ≤ R :=
    le_csSup bounded ⟨v,hv,rfl⟩
  have hr := (sq_nonneg _).trans (h t le_rfl)
  have hsup : R ≤ 3 * (A + B) + R/2 := by
    refine csSup_le (show J.Nonempty from ⟨_,t,mem_Iic.mpr le_rfl,rfl⟩) ?_
    rintro _ ⟨u,hu,rfl⟩
    change u ≤ t at hu
    change dist (x u) (y u)^2 ≤ _
    rcases le_total u s with hus | hus
    · linarith [hprev u hus]
    have hn : 0 ≤ 3 * (A+B) + R/2 := by positivity
    rw [← Real.le_sqrt (dist_nonneg) hn]
    apply (dist_pi_le_iff (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.le_sqrt dist_nonneg hn,Real.dist_eq,sq_abs]
    have hp := (pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist (x s) (y s) i) 2).trans
      (hprev s le_rfl)
    rw [Real.dist_eq,sq_abs] at hp
    have hd := drift_step hk hus hu r i hr h
    have hd' : 3 * (∫ v in Ioc s u, force P c x y r i v ∂clock)^2 ≤ R/2 := by
      linarith [mul_le_mul_of_nonneg_right small hr]
    have alg (a b d : ℝ) : a^2 ≤ 3 * (b^2 + d^2 + (a-b-d)^2) := by
      nlinarith [sq_nonneg (b-d),sq_nonneg (a-2*b-d),sq_nonneg (a-b-2*d)]
    linarith [alg (x u i - y u i) (x s i - y s i)
      (∫ v in Ioc s u, force P c x y r i v ∂clock),eq i u ⟨hus,hu⟩]
  intro u hu
  linarith [h u hu]

#print axioms path_absorb
abbrev Path (D : Finset ℤ) := ℝ≥0 → State D

def pre (x : Path D) (u : ℝ≥0) := Function.leftLim x u

lemma pre_sq (hx : IsCadlag x) (hy : IsCadlag y) {u : ℝ≥0} (hu : 0 < u) (ht : u ≤ t)
    {R : ℝ} (h : ∀ v ≤ t, dist (x v) (y v)^2 ≤ R) (i : ↥D) :
    (pre x u i - pre y u i)^2 ≤ R := by
  have : NeBot (𝓝[<] u) := nhdsLT_neBot_of_exists_lt ⟨0,hu⟩
  have hd := ((hx.tendsto_nhdsLT_leftLim u).dist (hy.tendsto_nhdsLT_leftLim u)).pow 2
  have hle : dist (pre x u) (pre y u)^2 ≤ R := by
    apply le_of_tendsto hd
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact h v ((show v < u from hv).le.trans ht)
  have hi := (pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist (pre x u) (pre y u) i) 2).trans hle
  rwa [Real.dist_eq,sq_abs] at hi

lemma path_bounded (hx : IsCadlag x) (hy : IsCadlag y) (t : ℝ≥0) :
    BddAbove ((fun u => dist (x u) (y u)^2) '' Iic t) := by
  have h := hx.continuous_comp₂ (φ := fun a b => dist a b ^ 2) hy
    (by unfold Function.uncurry; fun_prop)
  have hcomp : IsCompact (Iic t) := by
    rw [show Iic t = Icc (0 : ℝ≥0) t by ext u; simp]
    exact isCompact_Icc
  exact (isBounded_image_of_isCadlag_of_isCompact h hcomp).bddAbove

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index}

def residual (P : Model D) (c : ℝ) (X Y : Ω → Path D) (τ : Ω → WithTop ℝ≥0)
    (s : ℝ≥0) (i : ↥D) (u : ℝ≥0) (ω : Ω) :=
  X ω u i - Y ω u i - (X ω s i - Y ω s i) -
    (∫ v in Ioc s u, force P c (X ω) (Y ω) (τ ω) i v ∂clock)

/-- Local semimartingale identities. The martingale on the slab is
continued constantly past its right endpoint. No maximal bound is assumed. -/
structure Coupled (P : Model D) (N : MarkedPRM α μ F) (δ ε M : ℝ)
    (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (X Y : Ω → Path D) : Prop where
  stop : IsStoppingTime F τ
  paths : ∀ᵐ ω ∂μ, IsCadlag (X ω) ∧ IsCadlag (Y ω)
  equation : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ i : ↥D,
    let g := gap P s t δ ε M i (fun ω => pre (X ω)) (fun ω => pre (Y ω))
    ∃ (hp : MarkedPredictable F g) (hg : MemLp g 2 (μ.prod (intensity α)))
      (Z : ℝ≥0 → Ω → ℝ), (∀ᵐ ω ∂μ, IsCadlag (fun u => Z u ω)) ∧
      (∀ u, Z u =ᵐ[μ] N.process (hp.stopped stop) (stopped_memLp stop hg) u) ∧
      (∀ᵐ ω ∂μ, ∀ u ∈ Icc s t, Z u ω = residual P (compensation α M) X Y τ s i u ω)

#print axioms path_absorb

end Unified.Theory11
