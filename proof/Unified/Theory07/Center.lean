import Unified.Theory07.TestPositive

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace Unified.Theory07
variable {ℓ s M : ℝ} {h : ℝ → ℝ}

theorem potential_total (hl : 0 < ℓ) (hh : Density h) :
    Integrable (potential ℓ h) ∧ (∫ x, potential ℓ h x) = 2/ℓ := by
  let F := fun x y => kernel ℓ x y * h y
  have col (y : ℝ) : (fun x => F x y) = fun x => kernel ℓ y x * h y := by
    funext x
    simp only [F,kernel,abs_sub_comm x y]
  have meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    (kernel_cont ℓ).aestronglyMeasurable.mul hh.integrable.aestronglyMeasurable.comp_snd
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (integrable_prod_iff' meas).mpr
    constructor
    · refine Eventually.of_forall fun y => ?_
      change Integrable (fun x => F x y)
      rw [col]
      exact (kernel_L1 hl y).mul_const _
    · refine (hh.integrable.norm.const_mul (2/ℓ)).congr ?_
      refine Eventually.of_forall fun y => ?_
      change 2/ℓ * ‖h y‖ = ∫ x, ‖F x y‖
      have eq (x : ℝ) : ‖F x y‖ = kernel ℓ y x * ‖h y‖ := by
        change ‖(fun z => F z y) x‖ = _
        rw [col]
        simp only [norm_mul, Real.norm_eq_abs, kernel, abs_of_pos (exp_pos _)]
      simp_rw [eq, integral_mul_const, kernel_mass hl]
  refine ⟨hi.integral_prod_left,?_⟩
  change (∫ x, ∫ y, F x y) = _
  rw [integral_integral_swap (f := F) hi]
  have eq (y : ℝ) : (∫ x, F x y) = 2/ℓ * h y := by
    rw [col,integral_mul_const,kernel_mass hl]
  simp_rw [eq, integral_const_mul, hh.mass, mul_one]

def shift (a : ℝ) (h : ℝ → ℝ) (x : ℝ) := h (x+a)

theorem shift_density (a : ℝ) (hh : Density h) : Density (shift a h) := by
  have hp := measurePreserving_add_right (volume : Measure ℝ) a
  exact ⟨hp.quasiMeasurePreserving.ae (p := fun x => 0 ≤ h x) hh.nonneg, hp.integrable_comp_of_integrable (g := h) hh.integrable,
    (integral_add_right_eq_self h a).trans hh.mass, hp.integrable_comp_of_integrable (g := fun x => h x * h x) hh.square⟩

theorem shift_potential (ℓ a x : ℝ) (h : ℝ → ℝ) :
    potential ℓ (shift a h) x = potential ℓ h (x+a) := by
  unfold potential
  rw [← integral_add_right_eq_self (fun y => kernel ℓ (x+a) y * h y) a]
  simp only [kernel, shift, add_sub_add_right_eq_sub]

theorem shift_energy (ℓ s a : ℝ) (h : ℝ → ℝ) : energy ℓ s (shift a h) = energy ℓ s h := by
  unfold energy
  simp only [shift_potential, shift]
  rw [integral_add_right_eq_self (fun y => h y * potential ℓ h y) a,
    integral_add_right_eq_self (fun y => h y * h y) a]

theorem energy_le_cap (hl : 0 < ℓ) (hs : 0 < s) (hh : Density h)
    (hub : ∀ x, potential ℓ h x ≤ M) : energy ℓ s h ≤ M := by
  have hi := hh.integrable.mul_bdd (potential_meas ℓ hh) (Eventually.of_forall (potential_norm hl hh))
  have ht : (∫ x, h x * potential ℓ h x) ≤ ∫ x, h x * M := by
    apply integral_mono_ae hi (hh.integrable.mul_const M)
    filter_upwards [hh.nonneg] with x hx using mul_le_mul_of_nonneg_left (hub x) hx
  rw [integral_mul_const, hh.mass, one_mul] at ht
  exact (sub_le_self _ (mul_nonneg hs.le (integral_nonneg fun x => mul_self_nonneg _))).trans ht

theorem centered_sequence (hl : 0 < ℓ) (hs : 0 < s) (hu : s < 2/ℓ) :
    ∃ M : ℝ, 0 < M ∧ M ≤ 1 ∧ (∀ g, Density g → energy ℓ s g ≤ M) ∧
      ∃ u : ℕ → ℝ → ℝ, (∀ n, Density (u n)) ∧
        Tendsto (fun n => energy ℓ s (u n)) atTop (𝓝 M) ∧
        ∀ᶠ n in atTop, M/2 ≤ potential ℓ (u n) 0 := by
  let S := {z | ∃ g, Density g ∧ energy ℓ s g = z}
  obtain ⟨g,hg,hp⟩ := strict_test hl hs hu
  have hne : S.Nonempty := ⟨_,g,hg,rfl⟩
  have hub : 1 ∈ upperBounds S := by
    rintro _ ⟨k,hk,rfl⟩
    exact energy_le_cap hl hs hk fun x => (potential_bounds hl hk x).2
  let M := sSup S
  have hmax (k) (hk : Density k) : energy ℓ s k ≤ M :=
    le_csSup ⟨1,hub⟩ (show energy ℓ s k ∈ S from ⟨k,hk,rfl⟩)
  have hpos := hp.trans_le (hmax g hg)
  obtain ⟨v,_,hv,hv'⟩ := exists_seq_tendsto_sSup hne ⟨1,hub⟩
  have ex (n : ℕ) : ∃ k, Density k ∧ energy ℓ s k = v n ∧
      (M/2 < v n → M/2 ≤ potential ℓ k 0) := by
    obtain ⟨k,hk,he⟩ := hv' n
    by_cases hn : M/2 < v n
    · have ha : ∃ x, M/2 < potential ℓ k x := by
        by_contra h
        exact hn.not_ge (he ▸ energy_le_cap hl hs hk (fun x => le_of_not_gt fun ht => h ⟨x,ht⟩))
      obtain ⟨x,hx⟩ := ha
      exact ⟨shift x k, shift_density x hk, (shift_energy ℓ s x k).trans he,
        fun _ => by rw [shift_potential, zero_add]; exact hx.le⟩
    exact ⟨k,hk,he,fun ht => (hn ht).elim⟩
  choose u hd he hc using ex
  refine ⟨M,hpos,csSup_le hne hub,hmax,u,hd,?_,?_⟩
  · simpa only [he] using (show Tendsto v atTop (𝓝 M) from hv)
  · exact (hv.eventually (lt_mem_nhds (half_lt_self hpos))).mono hc

#print axioms potential_total
#print axioms shift_density
#print axioms shift_potential
#print axioms shift_energy
#print axioms energy_le_cap
#print axioms centered_sequence
#check centered_sequence
end Unified.Theory07
