import Unified.Theory11.Sample

noncomputable section
open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {D : Finset ℤ} {P : Model D}
    {N : MarkedPRM α μ F} {X Y : Ω → Path D} {τ : Ω → WithTop ℝ≥0}
    {T : ℝ≥0} {M : ℝ} {ε : ℕ → ℝ}

def realPath (X : Ω → Path D) (ω : Ω) (u : ℝ) := X ω u.toNNReal

/-- Both solutions use exactly the same list of atoms of the original
driver. The event is independent of the observation horizon, which need
not be deterministic or even a stopping time. -/
theorem layers_recorded {δ : ℝ} (hd : 0 < δ) (hM : δ < M)
    (hx : Layer P N δ M T τ X) (hy : Layer P N δ M T τ Y) :
    ∀ᵐ ω ∂μ, ∀ U ≤ T, (U : WithTop ℝ≥0) ≤ τ ω →
      ∃ S ms, Sample P U δ M (N.N ω) S ∧ Recorded P δ M U 0 S ms ∧
        Law P α δ M U (X ω) (X ω 0) S 0 ∧ Law P α δ M U (Y ω) (Y ω 0) S 0 ∧
        Follows P (compensation α δ) U (realPath X ω) ms 0 (X ω 0) ∧
        Follows P (compensation α δ) U (realPath Y ω) ms 0 (Y ω 0) := by
  filter_upwards [samples N P T M hd,ae_all_iff.mpr (layer_balance hx hd hM),
    ae_all_iff.mpr (layer_balance hy hd hM)] with ω hs hx' hy' U ht hτ
  obtain ⟨S,hS⟩ := hs U ht
  have hl := fun q hq => ((hS.exact_mem q).mp hq).2
  obtain ⟨ms,hr⟩ := record hd (show 0 ≤ U from bot_le) hl hS.simple (by
    intro q hq
    obtain ⟨i,hi⟩ := hl q hq
    exact hi.1.1)
  have fx := sample_law hS (fun i => hx' i U ht hτ)
  have fy := sample_law hS (fun i => hy' i U ht hτ)
  exact ⟨S,ms,hS,hr,fx,fy,law_follows hd hM hr fx,law_follows hd hM hr fy⟩

theorem finite_order {δ : ℝ} (hd : 0 < δ) (hM : δ < M)
    (hx : Layer P N δ M T τ X) (hy : Layer P N δ M T τ Y)
    (hab : ∀ᵐ ω ∂μ, X ω 0 ≤ Y ω 0) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, (u : WithTop ℝ≥0) ≤ τ ω →
      X ω u ≤ Y ω u ∧ (0 ≤ X ω 0 → 0 ≤ X ω u) := by
  filter_upwards [layers_recorded hd hM hx hy,hab] with ω h ho u ht hτ
  obtain ⟨_,_,_,_,_,_,fx,fy⟩ := h u ht hτ
  simpa [realPath] using cell_cutoff_order (compensation_nonneg α hd) fx fy ho u
    ⟨u.val_nonneg,le_rfl⟩

/-- Compare two given upper-cutoff solutions. Each positive lower cutoff
requires only solutions with matching initial values on the same driver.
The common list and maximal error estimate are both derived here. -/
theorem cap_order (hx : Layer P N 0 M T τ X) (hy : Layer P N 0 M T τ Y)
    (ix : Integrable (fun ω => ‖X ω 0‖^2) μ)
    (iy : Integrable (fun ω => ‖Y ω 0‖^2) μ)
    (hab : ∀ᵐ ω ∂μ, X ω 0 ≤ Y ω 0)
    (hp : ∀ n, 0 < ε n) (hm : ∀ n, ε n < M) (ha : Antitone ε)
    (hz : Tendsto ε atTop (𝓝 0))
    (U : Ω → ℝ≥0) (hu : ∀ ω, U ω ≤ T)
    (hstop : ∀ᵐ ω ∂μ, (U ω : WithTop ℝ≥0) ≤ τ ω)
    (approx : ∀ n, ∃ x y : Ω → Path D, Layer P N (ε n) M T τ x ∧
      Layer P N (ε n) M T τ y ∧
      (∀ᵐ ω ∂μ, X ω 0 = x ω 0 ∧ Y ω 0 = y ω 0)) :
    ∀ᵐ ω ∂μ, ∀ u ≤ U ω, X ω u ≤ Y ω u ∧ (0 ≤ X ω 0 → 0 ≤ X ω u) := by
  choose x y hX hY hinit using approx
  obtain ⟨C,hC⟩ := lower_cauchy P N T M (∫ ω, ‖X ω 0‖^2 ∂μ)
  obtain ⟨B,hB⟩ := lower_cauchy P N T M (∫ ω, ‖Y ω 0‖^2 ∂μ)
  choose R hR h1 using fun n => hC le_rfl (hp n).le (hm n) hx (hX n)
    ((hinit n).mono fun _ h => h.1) ix le_rfl
  choose S hS h2 using fun n => hB le_rfl (hp n).le (hm n) hy (hY n)
    ((hinit n).mono fun _ h => h.2) iy le_rfl
  let E := fun n ω => R n ω + S n ω
  have hi (n) : Integrable (E n) μ := (hR n).1.add (hS n).1
  have hcost (n) : (∫ ω, ‖E n ω‖ ∂μ) ≤
      (C+B) * ∫ z in Ioo 0 (ε n), z ^ 2 ∂marks α := by
    have he (ω) : ‖E n ω‖ = R n ω + S n ω :=
      (Real.norm_eq_abs _).trans (abs_of_nonneg (add_nonneg ((hR n).2.1 ω) ((hS n).2.1 ω)))
    simp only [he]
    rw [integral_add (hR n).1 (hS n).1, add_mul]
    exact add_le_add (h1 n) (h2 n)
  have result := cap_order_of_maximal_estimate P α hp ha hz hi (C+B) hcost
    (fun _ => 0) (fun ω => U ω) (fun ω => X ω 0) (fun ω => Y ω 0)
    (realPath X) (realPath Y) hab
  have hall := result (by
    intro n
    filter_upwards [hinit n,(hR n).2.2,(hS n).2.2,hstop,
      layers_recorded (hp n) (hm n) (hX n) (hY n)] with ω hw hr hs hτ hlist
    obtain ⟨_,ms,_,_,_,_,fx,fy⟩ := hlist (U ω) (hu ω) hτ
    rw [← hw.1] at fx
    rw [← hw.2] at fy
    refine ⟨ms,realPath (x n) ω,realPath (y n) ω,fx,fy,?_⟩
    intro u hut i
    have ht : u.toNNReal ≤ T := by
      change (u.toNNReal : ℝ) ≤ (T:ℝ)
      rw [Real.coe_toNNReal _ hut.1]
      exact hut.2.trans (hu ω)
    have coord (a b : State D) : (b i - a i)^2 ≤ dist a b ^ 2 := by
      have h := pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist b a i) 2
      rwa [Real.dist_eq,sq_abs,dist_comm] at h
    exact ⟨(coord _ _).trans ((hr _ ht).trans (le_add_of_nonneg_right ((hS n).2.1 ω))),
      (coord _ _).trans ((hs _ ht).trans (le_add_of_nonneg_left ((hR n).2.1 ω)))⟩)
  filter_upwards [hall] with ω hw
  intro u hut
  simpa [realPath] using hw u ⟨u.val_nonneg,hut⟩

#print axioms cap_order
theorem cap_unique (hM : 0 < M) (hx : Layer P N 0 M T τ X) (hy : Layer P N 0 M T τ Y)
    (ix : Integrable (fun ω => ‖X ω 0‖^2) μ) (he : ∀ᵐ ω ∂μ, X ω 0 = Y ω 0) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, X ω u = Y ω u := by
  obtain ⟨C,h⟩ := lower_cauchy P N T M (∫ ω, ‖X ω 0‖^2 ∂μ)
  obtain ⟨E,⟨hi,h0,hE⟩,hb⟩ := h le_rfl le_rfl hM hx hy he ix le_rfl
  simp only [Ioo_self,setIntegral_empty,mul_zero] at hb
  have hz := (integral_eq_zero_iff_of_nonneg h0 hi).mp
    (le_antisymm hb (integral_nonneg h0))
  filter_upwards [hz,hE] with ω hω hw
  intro u hu
  have hh := hw u hu
  rw [hω,Pi.zero_apply] at hh
  exact dist_eq_zero.mp (by nlinarith)

theorem uniform_cauchy {Z : ℕ → Ω → Path D}
    (layers : ∀ n, Layer P N (ε n) M T τ (Z n))
    (hp : ∀ n, 0 < ε n) (hm : ∀ n, ε n < M) (ha : Antitone ε)
    (hz : Tendsto ε atTop (𝓝 0)) {a : Ω → State D}
    (hi : Integrable (fun ω => ‖a ω‖^2) μ) (he : ∀ n, ∀ᵐ ω ∂μ, Z n ω 0 = a ω)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ k ≥ n, Budget μ (Z k) (Z n) T η := by
  obtain ⟨C,h⟩ := lower_cauchy P N T M (∫ ω, ‖a ω‖^2 ∂μ)
  have ht := (small_second_limit α hp ha hz).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hη)] with n hn
  intro k hk
  have eq : (fun ω => ‖Z k ω 0‖^2) =ᵐ[μ] fun ω => ‖a ω‖^2 :=
    (he k).mono fun ω hw => by simp only [hw]
  exact budget_mono (h (hp k).le (ha hk) (hm n) (layers k) (layers n)
    ((he k).and (he n) |>.mono fun _ hw => hw.1.trans hw.2.symm)
    (hi.congr eq.symm) (integral_congr_ae eq).le) (le_of_lt hn)

/-- Remove the moment restriction on the target paths by a countable
localization. Only localized solutions and their approximations require
the layer equation. Agreement of the stopped versions is explicit. -/
theorem localized_cap_order (hp : ∀ n, 0 < ε n) (hm : ∀ n, ε n < M)
    (ha : Antitone ε) (hz : Tendsto ε atTop (𝓝 0))
    (τs : ℕ → Ω → WithTop ℝ≥0) (U : ℕ → Ω → ℝ≥0) (hu : ∀ k ω, U k ω ≤ T)
    (hstop : ∀ k, ∀ᵐ ω ∂μ, (U k ω : WithTop ℝ≥0) ≤ τs k ω)
    (V W : ℕ → Ω → Path D)
    (loc : ∀ k, Layer P N 0 M T (τs k) (V k) ∧ Layer P N 0 M T (τs k) (W k) ∧
      Integrable (fun ω => ‖V k ω 0‖^2) μ ∧ Integrable (fun ω => ‖W k ω 0‖^2) μ ∧
      (∀ᵐ ω ∂μ, V k ω 0 ≤ W k ω 0))
    (approx : ∀ k n, ∃ x y : Ω → Path D, Layer P N (ε n) M T (τs k) x ∧
      Layer P N (ε n) M T (τs k) y ∧
      (∀ᵐ ω ∂μ, V k ω 0 = x ω 0 ∧ W k ω 0 = y ω 0))
    (cover : ∀ᵐ ω ∂μ, ∃ k, U k ω = T ∧ EqOn (X ω) (V k ω) (Iic T) ∧
      EqOn (Y ω) (W k ω) (Iic T)) :
    ∀ᵐ ω ∂μ, ∀ u ≤ T, X ω u ≤ Y ω u ∧ (0 ≤ X ω 0 → 0 ≤ X ω u) := by
  have ho (k) : ∀ᵐ ω ∂μ, ∀ u ≤ U k ω, V k ω u ≤ W k ω u ∧
      (0 ≤ V k ω 0 → 0 ≤ V k ω u) := by
    obtain ⟨hx,hy,ix,iy,hab⟩ := loc k
    exact cap_order hx hy ix iy hab hp hm ha hz (U k) (hu k) (hstop k) (approx k)
  filter_upwards [cover,ae_all_iff.mpr ho] with ω hw h
  obtain ⟨k,hk,hx,hy⟩ := hw
  intro u ht
  rw [hx (mem_Iic.mpr ht),hy (mem_Iic.mpr ht),hx (show (0:ℝ≥0) ∈ Iic T from mem_Iic.mpr bot_le)]
  exact h k u (by rw [hk]; exact ht)

#print axioms cap_unique
#print axioms uniform_cauchy
#print axioms localized_cap_order

end Unified.Theory11
