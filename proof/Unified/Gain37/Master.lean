import Unified.Gain37.Current
import Unified.DotTakeover.JointSamplingAncestorProjection14
import Unified.DotTakeover.ManyLogBundleAncestor
import Unified.DotTakeover.ManyLogBundleHitFixed
import Unified.DotTakeover.BiasedHitSelected

/-! A single sequence of physical trials. The old-center constant is
obtained after selecting that sequence. All candidate cutoffs have
already been included in the finite lists at the corresponding stages. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor.Many (oldAt)
open DotTakeover.JointSampling (selected_same_pair_ancestors SelectedAncestorRate
  SelectedHitRate selected_biased_hit_low_mass)
open DotTakeover.ManyLogBundle (fixed_first_short_ancestor_upper_occupation_hit_from_failure)
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ : ℝ} {K : Law} {F : FM → ℝ} {A : Measure ℝ → ℝ}
set_option maxHeartbeats 1600000

theorem old_centers (d : Data α γ) (p : ℕ → Pair.{0} α γ)
    (hp : Sampling d p cap) (hs : SelectedAncestorRate p) : Seen p := by
  obtain ⟨L,B,c,hL,hB,hc,go⟩ := selected_same_pair_ancestors d p hp hs
  apply seen_of_all
  intro t ht y hy
  refine ⟨L,B,c,zero_lt_one.trans hL,zero_lt_one.trans_le hB,hc,?_⟩
  have ht₀ : 0 ≤ t := by linarith [ht.1]
  have ht₁ : (1:ℝ≥0) ≤ t.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht₀]
    norm_num
    linarith [ht.1]
  have ht₂ : t.toNNReal ≤ (2:ℝ≥0) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht₀]
    norm_num
    linarith [ht.2]
  filter_upwards [go] with N hN
  obtain ⟨E,_,lim,hh⟩ := hN
  refine ⟨E,lim,?_⟩
  filter_upwards [hh] with n hn
  have a := hn t.toNNReal ht₁ ht₂ y hy
  rw [Real.coe_toNNReal _ ht₀] at a
  refine a.trans_eq ?_
  unfold oldAt
  apply Finset.sum_congr (show Ancestor14.lateExact N = band N from rfl)
  intro i _
  have eq : Exterior.h i = ManyLog.h i := by
    rw [Exterior.h,ManyLog.h,one_div,inv_pow]
  simp only [Exterior.r,eq,Ordinary.lowerAt,exponentA]
  have hs' : MeasurableSet {w | ManyLog.heat ((p n).Y (t - ManyLog.h i).toNNReal w)
      (ManyLog.h i) y ≤ B * (ManyLog.h i) ^ (powerIndex α γ)} :=
    measurableSet_le ((VisitPair.meas_heat (ManyLog.h i) y).comp
      (((Ordinary.weak (p n).lower).adapted (t - ManyLog.h i).toNNReal).mono
        ((p n).F.le _) le_rfl)) measurable_const
  rw [integral_indicator hs']

/-- The physical selected sequence yields all three estimates at once.
The low-mass bound has the actual mesh remainder and applies to all
the original adapted events. No new counterfamily is selected. -/
theorem read_selected (d : Data α γ) (wp : PaperWitness.{v} α γ K d.ρ F A)
    (w : Windows) (p : ℕ → Pair.{0} α γ) (hp : Sampling d p cap)
    (raw : RawRate d w p) (sel : SelectedAncestorRate p) :
    Seen p ∧ Upper (w.values d p) ∧
      SelectedHitRate d.admissible p w.D.toNNReal d.b w.R :=
  ⟨old_centers d p hp sel, projected_upper d wp w p hp raw,
    selected_biased_hit_low_mass d.admissible p (four w) raw⟩

/-- For every admissible set of log-gain parameters and the very same
spectral witness, the original gain holds on arbitrary carriers. -/
theorem full_log (d : Data α γ) (wp : PaperWitness.{v} α γ K d.ρ F A) :
    LogGain.{u} α γ d.C d.G := by
  apply lift_log d.admissible
  by_contra fail
  obtain ⟨_,_,_,_,fixed⟩ :=
    fixed_first_short_ancestor_upper_occupation_hit_from_failure.{0} d wp
  obtain ⟨H,D,hH,hD,choose⟩ := options d
  choose W wH wD _ wC one err using choose
  let e := fun q => Classical.choice (err q)
  let lists := fun j : ℕ => (e j.unpair.1).both d j.unpair.2
  obtain ⟨c,C,hc,hC,_,select⟩ :=
    fixed H hH (W 0).C₂
  let anchor : Windows := { W 0 with first := c, C₀ := C, first_pos := hc, C₀_pos := hC }
  obtain ⟨p,hp,tail,paid,_,_,_,raw,sel,_,_,_,_⟩ :=
    select anchor (wH 0) rfl rfl rfl lists fail
  have all (q i : ℕ) : Small p ((e q).both d i) := by
    have h := paid (Nat.pair q i)
    simpa only [lists,Nat.unpair_pair] using h
  have lower (q N : ℕ) : Small p ((e q).many d N) :=
    (all q N).restrict (fun _ hx => List.mem_append.mpr (.inl hx))
  have upper (q i : ℕ) : Small p ((e q).upper d i) :=
    (all q i).restrict (fun _ hx => List.mem_append.mpr (.inr hx))
  obtain ⟨seen,initial,_⟩ := read_selected d wp (W 0) p hp raw sel
  obtain ⟨q,a,ha,anc⟩ := selected_ancestors (p:=p) seen hH hD
  have lo := along d (W q) (e q) (one q) tail (lower q) (a:=a)
    (by rw [wH q,wD q,wC q]; exact anc)
  have up : Upper ((W q).values d p) := by
    by_cases hq : q = 0
    · subst q
      exact initial
    exact sample_upper d (W q) (e q) (radius_of_paper d.admissible wp) p cap hp
      (Eventually.of_forall (upper q))
  exact incompatible (x:=(W q).values d p)
    (mul_pos (mul_pos (W q).second_pos (W q).first_pos) ha) lo up

theorem full_return (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ) :
    LogGain.{u} α γ d.C d.G := by
  obtain ⟨K',ρ',F',A',wp,_⟩ := strict.{v} d.admissible
  have hρ := same_return wp r
  rw [← hρ] at wp
  exact full_log d wp

end Unified.Gain37
