import Unified.Local17.PhysicalBridge
import Unified.Local17.ShortHits

/-! The compactWindow conclusion for the main weight is enough.
No separate short-scale hitting or second moment premise is needed. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v

variable {K : Law} {α k b M C : ℝ}

theorem wide_integrable {s : ℝ} (sp : 0 < s) (μ : FM) (rd : heatRead K s μ) (k : ℝ) :
    Integrable wide (full K k s μ) := by
  let _ : IsProbabilityMeasure (full K k s μ) := ⟨full_mass k μ rd⟩
  have mw : Measurable (restoreZero 0 V) := restore_meas (measurable_weight my mz (1/4) 8)
  have int : Integrable (restoreZero 0 V) (full K k s μ) := by
    apply ((integrable_const (1:ℝ)).add (wide_short rd sp k).1).mono' mw.aestronglyMeasurable
    refine ae_of_all _ fun ν => ?_
    change ‖restoreZero 0 V ν‖ ≤ 1 + moment ν 128
    by_cases e : ν = 0
    · simp [e]
    let x : State := ⟨ν,e⟩
    change ‖restoreZero 0 V x.val‖ ≤ 1 + Y x
    have vx : 0 ≤ V x := (weight_pos yp zn (1/4) 8 x).le
    rw [restoreZero_val,Real.norm_of_nonneg vx]
    apply (weight_le yp zn (1/4) 8 x).trans
    rcases le_total (Y x) 1 with h|h
    · exact (Real.rpow_le_one (yp x).le h (by norm_num : (0:ℝ) ≤ 1/4)).trans
        (le_add_of_nonneg_right (yp x).le)
    · exact ((Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)).trans (le_add_of_nonneg_left zero_le_one)
  rwa [restore_V] at int

theorem wide_powers (hb : b ∈ Ioo (0:ℝ) 1)
    (ini : ∀ μ, K 0 μ = Measure.dirac μ)
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (sem : scaleLaw K k) (n : ℕ) :
    (act (full K k b))^[n] wide = readQ K focus k (b^n) wide := by
  have mw : Measurable wide := by
    rw [← restore_V]
    exact restore_meas (measurable_weight my mz (1/4) 8)
  induction n with
  | zero =>
    funext μ
    simp only [Function.iterate_zero_apply,pow_zero,readQ,sub_self,Real.toNNReal_zero,
      ini,focus_one]
    exact (integral_dirac' wide μ mw.stronglyMeasurable).symm
  | succ n ih =>
    have hn (j : ℕ) : b^j ∈ Ioc (0:ℝ) 1 :=
      ⟨pow_pos hb.1 _,pow_le_one₀ hb.1.le hb.2.le⟩
    funext μ
    have i : Integrable wide ((full K k (b^n) ∘ₖ full K k b) μ) := by
      rw [sem b ⟨hb.1,hb.2.le⟩ _ (hn n),← pow_succ']
      exact wide_integrable (hn _).1 μ (law _ (hn _) μ) k
    rw [Function.iterate_succ_apply',ih, ← show act (full K k (b^n)) wide =
      readQ K focus k (b^n) wide from funext (full_read mw _),← full_read mw,
      pow_succ',← sem b ⟨hb.1,hb.2.le⟩ _ (hn n)]
    exact (Kernel.integral_comp i).symm

theorem short_control_of_window (hb : 0 < b)
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ)
    (win : ∀ s ∈ Icc b 1, ∀ μ, readQ K focus k s wide μ ≤ C * wide μ) :
    shortControl K k b C := by
  intro r F lim s hs μ
  have sp := hb.trans_le hs.1
  have rd := law s ⟨sp,hs.2⟩ μ
  have int := wide_integrable sp μ rd k
  rw [← restore_V] at int
  have mw : Measurable (restoreZero 0 V) := restore_meas (measurable_weight my mz (1/4) 8)
  have cmp : restoreZero 0 F ≤ restoreZero 0 V := by
    intro ν
    by_cases e : ν = 0
    · simp [e]
    let x : State := ⟨ν,e⟩
    change restoreZero 0 F x.val ≤ restoreZero 0 V x.val
    rw [restoreZero_val,restoreZero_val]
    exact (lim.2.2.2.2.2.1 x).2.1
  refine (integral_mono (full_integrable lim sp μ rd) int cmp).trans ?_
  change act (full K k s) (restoreZero 0 V) μ ≤ _
  rw [full_read mw,restore_V]
  exact win s hs μ

def wideAux (u : ℝ) (μ : FM) :=
  moment μ 128 ^ u * (1 + moment μ 1) ^ (-12:ℝ)

theorem restore_aux {u : ℝ} (hu : 0 < u) :
    restoreZero 0 (auxWeight Y Z u) = wideAux u := by
  funext μ
  by_cases e : μ = 0
  · rw [e,restoreZero_zero,wideAux,moment_zero,Real.zero_rpow hu.ne',zero_mul]
  let x : State := ⟨μ,e⟩
  change restoreZero 0 (auxWeight Y Z u) x.val = wideAux u x.val
  rw [restoreZero_val]
  change Y x ^ u / (1+Z x)^12 = Y x ^ u * (1+Z x)^(-12:ℝ)
  rw [Real.rpow_neg (by linarith [zp x] : 0 ≤ 1+Z x),div_eq_mul_inv,
    show (12:ℝ) = ((12:ℕ) : ℝ) by norm_num,Real.rpow_natCast]

theorem unit_drift {W : FM → ℝ} {f : State → ℝ} (hb : 0 < b)
    (mf : Measurable f) (e : restoreZero 0 f = W)
    (h : ∀ μ ∉ region M, readQ K focus k b W μ ≤ b * Real.sqrt b * W μ) :
    ∀ μ ∉ box Y Z M, act (transition K k b) f μ ≤ b ^ (3/2:ℝ) * f μ := by
  intro μ hμ
  have ne : μ.val ∉ region M := fun a => hμ ⟨a.2,a.1⟩
  have est := h μ.val ne
  rw [← e,read_act mf,restoreZero_val,Real.sqrt_eq_rpow] at est
  rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hb,Real.rpow_one]
  exact est

theorem physical_window (starts : ∀ μ, atStart.{v} K α μ)
    (ck : ∀ μ t s, K (t+s) μ = (K t μ).bind (K s)) (z : scaling K k)
    (hb : b ∈ Ioo (0:ℝ) (1/16)) (hm : 0 < M)
    (off : ∀ μ ∉ region M, readQ K focus k b wide μ ≤ b * Real.sqrt b * wide μ)
    (aux : ∀ u ∈ ({1/8, 3/8} : Set ℝ), ∀ μ ∉ region M,
      readQ K focus k b (wideAux u) μ ≤ b * Real.sqrt b * wideAux u μ)
    (sm : Smoothing (transition K k b) V (modulus Y cost (1/8)))
    (vague : testSmoothing (transition K k b) (1/8)) (access : zoomAccess K k b)
    (hc : 0 ≤ C) (win : ∀ s ∈ Icc b 1, ∀ μ, readQ K focus k s wide μ ≤ C * wide μ)
    {B D : ℝ} (hB : 0 < B) (hd : 0 < D)
    {Ω : Type*} [MeasurableSpace Ω] {p : Measure Ω} [IsProbabilityMeasure p]
    {H : Set Ω} (ph : 0 < p.real H)
    {N : ℕ → ℕ} {A : ∀ n, Fin (N n) → Set Ω} {x : ∀ n, Fin (N n) → FM}
    (cover : ∀ n, H ⊆ ⋃ i, A n i)
    (num : ∀ n, (N n : ℝ) ≤ B * (b ^ (1/2 : ℝ))⁻¹ ^ n)
    (events : ∀ n i, p.real (A n i) ≤ B * readQ K focus k (b^n) wide (x n i))
    (weights : ∀ n i, wide (x n i) ≤ D) :
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    radiusLimit (transition K k b) r ∧ r ∈ Ico (b ^ (1/2:ℝ)) 1 ∧
    ρ ∈ Ioc (0:ℝ) (1/2) ∧ b ^ ρ = r ∧
    (∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) ∧
      @Measurable State ℝ (borel State) inferInstance F ∧
      ∃ S, 0 ≤ S ∧ spectralHolder (restoreZero 0 F) S (1/8)) ∧
    ∃ G : FM → ℝ, Measurable G ∧ @Measurable FM ℝ (borel FM) inferInstance G ∧ G 0 = 0 ∧
      (∀ μ, 0 ≤ G μ ∧ G μ ≤ wide μ) ∧ (∀ μ, μ ≠ 0 → 0 < G μ) ∧
      (⨆ μ : State, G μ.val / wide μ.val) = 1 ∧ positiveBoxes G ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s G μ = s ^ ρ * G μ := by
  obtain ⟨markov,ini,sem,_,law⟩ := state_interface starts ck z
  let _ : ∀ t, IsMarkovKernel (K t) := markov
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have hit := short_hits_of_access starts (scale_law z sem) bi access
  have off' := unit_drift hb.1 (measurable_weight my mz (1/4) 8) restore_V off
  have up (u : ℝ) (hu : u ∈ ({1/8, 3/8} : Set ℝ)) : 0 < u := by
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl <;> norm_num
  have aux' (u : ℝ) (hu : u ∈ ({1/8, 3/8} : Set ℝ)) :=
    unit_drift hb.1 (measurable_weight my mz u 12) (restore_aux (up u hu)) (aux u hu)
  refine physical_bridge_control starts ck z hb hm off' aux' sm vague access hit hc
    (short_control_of_window hb.1 law win) hB hd ph cover num ?_ weights
  intro n i
  rw [wide_powers bi ini law (scale_law z sem)]
  exact events n i

end Unified.Local17.Physical
