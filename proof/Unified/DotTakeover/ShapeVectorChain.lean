import Unified.Theory09.VectorTaylor
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.DotTakeover.ShapeVectorChain
open Unified.Theory09

variable {ι : Type*} [Fintype ι]

/-- Product of finitely many absolutely continuous real paths is AC in
the actual finite-vector sup norm used by the existing stable machinery. -/
theorem ac_pi {f : ℝ → ι → ℝ} {a b : ℝ}
    (h : ∀ i, AbsolutelyContinuousOnInterval (fun t => f t i) a b) :
    AbsolutelyContinuousOnInterval f a b := by
  classical
  unfold AbsolutelyContinuousOnInterval at *
  have ht := tendsto_finsetSum Finset.univ (fun i _ => h i)
  simp only [Finset.sum_const_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg (fun _ _ => dist_nonneg))
    (Eventually.of_forall fun E => ?_) ht
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  apply (dist_pi_le_iff (Finset.sum_nonneg (fun _ _ => dist_nonneg))).2
  intro i
  exact Finset.single_le_sum (fun _ _ => dist_nonneg) (Finset.mem_univ i)

theorem boundedDerivatives_lipschitz {φ : (ι → ℝ) → ℝ} {M : ℝ}
    (h : BoundedDerivatives φ M) : ∃ C : ℝ≥0, LipschitzWith C φ := by
  have hM := (norm_nonneg _).trans (h.first 0)
  refine ⟨⟨M,hM⟩,lipschitzWith_of_nnNorm_fderiv_le (h.smooth.differentiable (by norm_num)) fun x => ?_⟩
  exact_mod_cast h.first x

/-- Nonlinear fundamental theorem along an absolutely continuous finite vector
path. The chain derivative is the actual Frechet derivative on the sup-norm
finite product, not coordinatewise independent assumptions on the test. -/
theorem vector_ac_chain {φ : (ι → ℝ) → ℝ} {M a b : ℝ} (hφ : BoundedDerivatives φ M)
    {f df : ℝ → ι → ℝ} (hf : ∀ i, AbsolutelyContinuousOnInterval (fun t => f t i) a b)
    (hd : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt f (df t) t) :
    IntervalIntegrable (fun t => fderiv ℝ φ (f t) (df t)) volume a b ∧
    (∫ t in a..b, fderiv ℝ φ (f t) (df t)) = φ (f b) - φ (f a) := by
  obtain ⟨C,hC⟩ := boundedDerivatives_lipschitz hφ
  have hAC := hC.comp_absolutelyContinuousOnInterval (ac_pi hf)
  have hEq : ∀ᵐ t, t ∈ uIcc a b → deriv (φ ∘ f) t = fderiv ℝ φ (f t) (df t) := by
    filter_upwards [hd] with t ht htr
    exact (((hφ.smooth.differentiable (by norm_num) (f t)).hasFDerivAt).comp_hasDerivAt t (ht htr)).deriv
  have he : deriv (φ ∘ f) =ᵐ[volume.restrict (uIoc a b)] fun t => fderiv ℝ φ (f t) (df t) := by
    filter_upwards [ae_restrict_of_ae hEq,ae_restrict_mem measurableSet_uIoc] with t ht htr
    exact ht (uIoc_subset_uIcc htr)
  refine ⟨?_,?_⟩
  · rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp hAC.intervalIntegrable_deriv).congr he
  · change _ = (φ ∘ f) b - (φ ∘ f) a
    rw [← intervalIntegral.integral_congr_ae_restrict he]
    exact hAC.integral_deriv_eq_sub

/-- A finite vector drift path with the exact time-integrated scalar
coordinates from the physical weak equations / finite-band compensators. -/
def driftCurve (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => v i + ∫ s in a..t, d s i

omit [Fintype ι] in
theorem driftCurve_ac {a b : ℝ} (v : ι → ℝ) {d : ℝ → ι → ℝ}
    (hd : ∀ i, IntervalIntegrable (fun t => d t i) volume a b) (i : ι) :
    AbsolutelyContinuousOnInterval (fun t => driftCurve a v d t i) a b := by
  exact ((LipschitzWith.const (v i)).lipschitzOnWith.absolutelyContinuousOnInterval).add
    ((hd i).absolutelyContinuousOnInterval_intervalIntegral (by simp))

theorem driftCurve_ae_deriv {a b : ℝ} (v : ι → ℝ) {d : ℝ → ι → ℝ}
    (hd : ∀ i, IntervalIntegrable (fun t => d t i) volume a b) :
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (driftCurve a v d) (d t) t := by
  have hAE : ∀ᵐ t, ∀ i, t ∈ uIcc a b →
      HasDerivAt (fun q => ∫ s in a..q, d s i) (d t i) t := by
    exact ae_all_iff.mpr (fun i => ((hd i).ae_hasDerivAt_integral).mono fun t ht ht' => ht ht' a (by simp))
  filter_upwards [hAE] with t ht htr
  apply hasDerivAt_pi.mpr
  intro i
  exact (ht i htr).const_add (v i)

theorem driftCurve_chain {φ : (ι → ℝ) → ℝ} {M a b : ℝ}
    (hφ : BoundedDerivatives φ M) (v : ι → ℝ) {d : ℝ → ι → ℝ}
    (hd : ∀ i, IntervalIntegrable (fun t => d t i) volume a b) :
    IntervalIntegrable (fun t => fderiv ℝ φ (driftCurve a v d t) (d t)) volume a b ∧
    (∫ t in a..b, fderiv ℝ φ (driftCurve a v d t) (d t)) =
      φ (driftCurve a v d b) - φ v := by
  have h := vector_ac_chain hφ (driftCurve_ac v hd) (driftCurve_ae_deriv v hd)
  have he : driftCurve a v d a = v := by funext i; simp [driftCurve]
  rw [he] at h
  exact h


/-- Actual càdlàg finite-jump vector path: the continuous part is the
integrated finite vector drift, and jumps are included at their right endpoint. -/
noncomputable def finiteJumpPath (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ := by
  classical
  exact driftCurve a v d t + ∑ s ∈ S.filter (fun s => s ≤ t), J s

/-- The corresponding left-limit path at every jump time. -/
noncomputable def finiteJumpLeft (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ := by
  classical
  exact driftCurve a v d t + ∑ s ∈ S.filter (fun s => s < t), J s

def jumpChange (φ : (ι → ℝ) → ℝ) (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) (t : ℝ) :=
  φ (finiteJumpPath a v d S J t)-φ (finiteJumpLeft a v d S J t)

omit [Fintype ι] in
theorem driftCurve_rebase {a b t : ℝ} (v : ι → ℝ) {d : ℝ → ι → ℝ}
    (hab : ∀ i, IntervalIntegrable (fun r => d r i) volume a b)
    (hbt : ∀ i, IntervalIntegrable (fun r => d r i) volume b t)
    (C : ι → ℝ) :
    driftCurve b (driftCurve a v d b+C) d t = driftCurve a v d t+C := by
  funext i
  change v i+(∫ r in a..b, d r i)+C i+(∫ r in b..t, d r i) =
    v i+(∫ r in a..t, d r i)+C i
  rw [← intervalIntegral.integral_add_adjacent_intervals (hab i) (hbt i)]
  ring

omit [Fintype ι] in
theorem finiteJumpLeft_insert_before (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) {m t : ℝ} (ht : t ≤ m) :
    finiteJumpLeft a v d (insert m S) J t = finiteJumpLeft a v d S J t := by
  classical
  simp [finiteJumpLeft,Finset.filter_insert,not_lt.mpr ht]

omit [Fintype ι] in
theorem finiteJumpPath_insert_before (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) {m t : ℝ} (ht : t < m) :
    finiteJumpPath a v d (insert m S) J t = finiteJumpPath a v d S J t := by
  classical
  simp [finiteJumpPath,Finset.filter_insert,not_le.mpr ht]

omit [Fintype ι] in
theorem finiteJumpPath_all (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) {t : ℝ} (ht : ∀ s ∈ S, s ≤ t) :
    finiteJumpPath a v d S J t = driftCurve a v d t + ∑ s ∈ S, J s := by
  classical
  unfold finiteJumpPath
  rw [Finset.filter_true_of_mem ht]

omit [Fintype ι] in
theorem finiteJumpLeft_all (a : ℝ) (v : ι → ℝ) (d : ℝ → ι → ℝ)
    (S : Finset ℝ) (J : ℝ → ι → ℝ) {t : ℝ} (ht : ∀ s ∈ S, s < t) :
    finiteJumpLeft a v d S J t = driftCurve a v d t + ∑ s ∈ S, J s := by
  classical
  unfold finiteJumpLeft
  rw [Finset.filter_true_of_mem ht]

/-- Genuine deterministic nonlinear Itô chain for a finite-jump vector with
integrable continuous drift. This is the pathwise formula needed for the
actual finite stable mark bands. Every jump time in (a,b], including a jump
at the stopping endpoint, is accounted for. -/
theorem finite_jump_chain {φ : (ι → ℝ) → ℝ} {M a : ℝ} (hφ : BoundedDerivatives φ M)
    (v : ι → ℝ) (d : ℝ → ι → ℝ) (S : Finset ℝ) (J : ℝ → ι → ℝ)
    {b : ℝ} (hab : a ≤ b) (hS : ∀ s ∈ S, s ∈ Ioc a b)
    (hd : ∀ i, IntervalIntegrable (fun t => d t i) volume a b) :
    let integrand := fun t => fderiv ℝ φ (finiteJumpLeft a v d S J t) (d t)
    IntervalIntegrable integrand volume a b ∧
    (∫ t in a..b, integrand t) + ∑ t ∈ S, jumpChange φ a v d S J t =
      φ (finiteJumpPath a v d S J b) - φ v := by
  classical
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    simpa [finiteJumpPath,finiteJumpLeft,jumpChange] using driftCurve_chain hφ v hd
  | insert m S hm ih =>
    have hmn : m ∉ S := fun hm' => (lt_irrefl _ (hm m hm'))
    have hmab := hS m (Finset.mem_insert_self _ _)
    have hS' (s : ℝ) (hs : s ∈ S) : s ∈ Ioc a m :=
      ⟨(hS s (Finset.mem_insert_of_mem hs)).1,(hm s hs).le⟩
    have hda (i : ι) : IntervalIntegrable (fun t => d t i) volume a m :=
      (hd i).mono (by rw [uIcc_of_le hmab.1.le,uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hmab.2) le_rfl
    have hdb (i : ι) : IntervalIntegrable (fun t => d t i) volume m b :=
      (hd i).mono (by rw [uIcc_of_le hmab.2,uIcc_of_le hab]; exact Icc_subset_Icc hmab.1.le le_rfl) le_rfl
    let vM := finiteJumpPath a v d (insert m S) J m
    let C := ∑ r ∈ insert m S, J r
    have hM : vM = driftCurve a v d m+C := finiteJumpPath_all a v d _ J
      (fun s hs => by
        rcases Finset.mem_insert.mp hs with e|hs
        · rw [e]
        · exact (hm s hs).le)
    have hT : finiteJumpPath a v d (insert m S) J b = driftCurve m vM d b := by
      rw [hM,driftCurve_rebase v hda hdb C,finiteJumpPath_all]
      exact fun s hs => (hS s hs).2
    have hPreM : finiteJumpLeft a v d (insert m S) J m = finiteJumpPath a v d S J m := by
      rw [finiteJumpLeft_insert_before a v d S J le_rfl,finiteJumpLeft_all a v d S J hm,
        finiteJumpPath_all a v d S J (fun s hs => (hm s hs).le)]
    have hLeftA (t : ℝ) (ht : t ≤ m) :
        finiteJumpLeft a v d (insert m S) J t = finiteJumpLeft a v d S J t :=
      finiteJumpLeft_insert_before a v d S J ht
    have hLeftB (t : ℝ) (ht : t ∈ Ioc m b) :
        finiteJumpLeft a v d (insert m S) J t = driftCurve m vM d t := by
      have hdt (i : ι) : IntervalIntegrable (fun t => d t i) volume m t :=
        (hdb i).mono (by rw [uIcc_of_le ht.1.le,uIcc_of_le hmab.2]; exact Icc_subset_Icc le_rfl ht.2) le_rfl
      rw [hM,driftCurve_rebase v hda hdt C,finiteJumpLeft_all]
      intro s hs
      rcases Finset.mem_insert.mp hs with e|hs
      · simpa [e] using ht.1
      · exact (hm s hs).trans ht.1
    have ⟨hIa,hEa⟩ := ih hmab.1.le hS' hda
    have ⟨hIb,hEb⟩ := driftCurve_chain hφ vM hdb
    let F := fun t => fderiv ℝ φ (finiteJumpLeft a v d (insert m S) J t) (d t)
    let Fa := fun t => fderiv ℝ φ (finiteJumpLeft a v d S J t) (d t)
    let Fb := fun t => fderiv ℝ φ (driftCurve m vM d t) (d t)
    have hEA : Fa =ᵐ[volume.restrict (uIoc a m)] F := by
      rw [uIoc_of_le hmab.1.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold Fa F
      rw [hLeftA t ht.2]
    have hEB : Fb =ᵐ[volume.restrict (uIoc m b)] F := by
      rw [uIoc_of_le hmab.2]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold Fb F
      rw [hLeftB t ht]
    have hIa' : IntervalIntegrable F volume a m := hIa.congr_ae hEA
    have hIb' : IntervalIntegrable F volume m b := hIb.congr_ae hEB
    have hsum : (∑ t ∈ insert m S, jumpChange φ a v d (insert m S) J t) =
        (φ vM - φ (finiteJumpPath a v d S J m)) + ∑ t ∈ S, jumpChange φ a v d S J t := by
      rw [Finset.sum_insert hmn]
      unfold jumpChange at *
      rw [hPreM]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      rw [finiteJumpPath_insert_before a v d S J (hm t ht),hLeftA t (hm t ht).le]
    refine ⟨hIa'.trans hIb',?_⟩
    change (∫ t in a..b, F t) + (∑ t ∈ insert m S, jumpChange φ a v d (insert m S) J t) =
      φ (finiteJumpPath a v d (insert m S) J b) - φ v
    rw [← intervalIntegral.integral_add_adjacent_intervals hIa' hIb',
      ← intervalIntegral.integral_congr_ae_restrict hEA,← intervalIntegral.integral_congr_ae_restrict hEB,hsum,hT]
    change (∫ t in a..m, Fa t)+(∫ t in m..b, Fb t)+_ = _
    change (∫ t in a..m, Fa t)+(∑ t ∈ S, jumpChange φ a v d S J t) =
      φ (finiteJumpPath a v d S J m)-φ v at hEa
    change (∫ t in m..b, Fb t) = φ (driftCurve m vM d b)-φ vM at hEb
    rw [hEb]
    linarith

#print axioms finite_jump_chain

#print axioms ac_pi
#print axioms vector_ac_chain
#print axioms driftCurve_ae_deriv
#print axioms driftCurve_chain
end Unified.DotTakeover.ShapeVectorChain
