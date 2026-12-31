import Unified.Theory12.HeatAbsorbedProfileCompact
import Unified.Theory12.HeatAbsorbedProfileWindow

noncomputable section
open MeasureTheory Set Filter Topology
namespace Unified.Theory12
open HAP

/-- The family of entire short absorption profiles, with no common
unweighted mass bound. Endpoints include zero lag in both heat terms. -/
theorem d_heat_absorbed_profile {γ M : ℝ} {f : ℝ → ℝ} {A : Set (ℝ → ℝ)}
    (hp : 0 < γ) (hq : γ < 1) (cf : Continuous f) (sf : HasCompactSupport f)
    (nf : ∀ x, 0 ≤ f x) (ha : ∀ g ∈ A, Integrable g ∧ 0 ≤ᵐ[volume] g ∧ mass128 g ≤ M)
    (hc : localCompact A) :
    (∀ g ∈ A, ∀ᵐ x ∂volume, ∀ r ∈ Icc (0:ℝ) 1,
      z γ f g r x = g x - ∫ v in Ioc 0 r, src γ f g v x) ∧
    (∀ g ∈ A, ∀ v ∈ Icc (0:ℝ) 1, Integrable (src γ f g v)) ∧
    TotallyBounded (packed (sources γ f A)) ∧
    ∀ I : Set ℝ, IsCompact I → ∀ ε > (0:ℝ), ∃ δ₀ > (0:ℝ),
      ∀ δ ∈ Icc (0:ℝ) δ₀, ∀ g ∈ A, ∀ r ∈ Icc (0:ℝ) 1,
      (∫ x in I, |bar γ f g δ r x - z γ f g r x|) ≤ ε := by
  have h : Coeff γ f := ⟨hp,hq,cf,sf,nf⟩
  have i : ∀ g ∈ A, Integrable g ∧ 0 ≤ᵐ[volume] g :=
    fun _ hg => ⟨(ha _ hg).1,(ha _ hg).2.1⟩
  refine ⟨fun g hg => (i _ hg).2.mono fun x hx _ hr =>
      z_eq hp hq f (g:=g) (x:=x) hx hr.1,
    fun g hg _ hv => src_int h (i _ hg).1 (i _ hg).2 hv.1,
    source_compact h i hc,?_⟩
  intro I hI ε he
  obtain ⟨s,hs,H⟩ := d_heat_uniform hI ha hc (half_pos he)
  obtain ⟨t,ht,L⟩ := src_uniform hI h i hc (half_pos he)
  refine ⟨min s t,lt_min hs ht,?_⟩
  intro δ hd g hg r hr
  have p := hd.1
  have a : δ*r ∈ Icc (0:ℝ) s := ⟨mul_nonneg p hr.1,
    (mul_le_of_le_one_right p hr.2).trans (hd.2.trans (min_le_left _ _))⟩
  refine (bar_error hI h (i g hg).1 (i g hg).2 p hr (half_pos he) (H g hg _ a) ?_).trans_eq
    (add_halves ε)
  intro v hv
  exact L g hg v ⟨hv.1.le,hv.2.trans hr.2⟩ (δ*(r-v))
    ⟨mul_nonneg p (sub_nonneg.mpr hv.2),
      (mul_le_of_le_one_right p ((sub_le_self _ hv.1.le).trans hr.2)).trans
        (hd.2.trans (min_le_right _ _))⟩

end Unified.Theory12
