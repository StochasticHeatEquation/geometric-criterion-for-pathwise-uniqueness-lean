import Group12Main.Identify
import Group12Main.Original
import Group12Main.DyadicCore
import Actual.ContinuousProfile

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
namespace SHEUnified.Group12.Slice
universe v
variable {K : Law} {α γ k b R L A d ε : ℝ} {μ ν : FM}


open SHEUnified.Group11
open SHEClosed.Actual SHEClosed.Actual.Regularity
open SHEClosed.Conditional SHEClosed.Joint
variable {T : ℝ≥0} {q H M : ℝ}

theorem mass_moments (a : actualLaw.{0} K α γ) (T : ℝ≥0) (μ : FM) :
    Integrable (fun ν : FM => (ν.mass:ℝ)) (K T μ) ∧
    (∫ ν, (ν.mass:ℝ) ∂K T μ) = (μ.mass:ℝ) := by
  rcases a with ⟨h,rfl,rfl,_⟩ | ⟨e,h,rfl,rfl,_⟩
  · obtain ⟨Ω,m,P,pr,F,c,r,W,X,u,sol⟩ := Theory15.white_full.{0} h μ
    have w := Discount.as_white sol
    exact Original.mass_map (Original.white_heat w) w.paths.initial w.paths.adapted T
      (Shift.white_from_state sol T)
  obtain ⟨Ω,m,P,pr,F,c,r,D,X,u,sol⟩ := Theory15.jump_full.{0} (b := e) h μ
  have w := Discount.as_jump sol
  exact Original.mass_map (Original.marked_heat w) w.paths.initial w.paths.adapted T
    (Shift.jump_from_state sol T)

lemma prefactor_cont : Continuous (fun μ : FM => prefactor μ) := by
  have e (μ : FM) : μ.toMeasure.real univ = (μ.mass:ℝ) := by
    rw [Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
  simp_rw [prefactor,e]
  exact (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).mul continuous_const

lemma predict_cont (t k γ C : ℝ) :
    Continuous (fun μ : FM => predictC μ t k γ C) := by
  unfold predictC momentConstant
  exact continuous_const.mul (continuous_const.mul (continuous_const.add prefactor_cont))

lemma white_cont (hg : 1/2 ≤ γ ∧ γ < 1) (t q : ℝ) :
    Continuous (whiteSpace γ t q) := by
  unfold whiteSpace whiteDiffC
  refine continuous_const.mul (Continuous.rpow_const ?_ (fun _ => .inr (by norm_num)))
  refine Continuous.mul (Continuous.mul ?_ continuous_const) continuous_const
  exact (predict_cont _ _ _ _).rpow_const (fun _ => .inr (by linarith [hg.1]))

lemma jump_cont (e : Stable.Index) (hg : 1/e.val ≤ γ ∧ γ < 1) (t q H : ℝ) :
    Continuous (jumpSpace e γ t q H) := by
  have ep := zero_lt_one.trans e.property.1
  have pg := (one_div_pos.mpr ep).trans_le hg.1
  unfold jumpSpace jumpDiffC
  refine continuous_const.mul (Continuous.rpow_const ?_ (fun _ => .inr (by positivity)))
  refine Continuous.mul ?_ continuous_const
  exact (continuous_const.mul (predict_cont _ _ _ _)).rpow_const (fun _ => .inr (by positivity))

/-- The observable is native to the physical fixed time. The grid bound
    concerns the centered noise, so the deterministic heat term is added
    only after a common spatial scale has been chosen. -/
structure Frame (Q : Measure FM) (T : ℝ≥0) (μ : FM) (q H L : ℝ) where
  Ω : Type
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  Y : Ω → FM
  S : ℝ → Ω → ℝ
  my : Measurable Y
  ms : ∀ x, Measurable (S x)
  law : P.map Y = Q
  inc : SHEClosed.Actual.Regularity.modulus P S q H L
  fixed : ∀ᵐ ω ∂P,
    Continuous (fun x => (HeatStart.evolve μ T x + version S x ω).toNNReal) ∧
    (Y ω).toMeasure = Paths.densityMeasure
      (fun x => (HeatStart.evolve μ T x + version S x ω).toNNReal)

lemma enlarge {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : ℝ → Ω → ℝ}
    (h : SHEClosed.Actual.Regularity.modulus P S q H L) (le : L ≤ M) :
    SHEClosed.Actual.Regularity.modulus P S q H M := by
  intro x z
  exact (h x z).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right le (Real.rpow_nonneg (abs_nonneg _) _)))

/-- The stochastic estimates here come directly from the weak equations
    at every compact or singular start, including zero. -/
theorem actual_frames (a : actualLaw.{0} K α γ) (ht : 0 < T)
    {x : ℕ → FM} {y : FM} (tx : Tendsto x atTop (𝓝 y)) :
    ∃ q H L : ℝ, 0 < q ∧ 1 < H*q ∧ 0 ≤ L ∧
      ∀ n, Nonempty (Frame (K T (x n)) T (x n) q H L) := by
  rcases a with ⟨h,rfl,rfl,_⟩ | ⟨e,h,rfl,rfl,_⟩
  · obtain ⟨L,p⟩ := (((white_cont h T 4).tendsto y).comp tx).bddAbove_range
    refine ⟨4,1/2,max L 0,by norm_num,by norm_num,le_max_right _ _,?_⟩
    intro n
    obtain ⟨Ω,m,P,pr,F,c,r,W,X,u,sol⟩ := Theory15.white_full.{0} h (x n)
    have w := Discount.as_white sol
    have s := gaussian_spatial w ht (by norm_num : (2:ℝ) ≤ 4)
    refine ⟨{ Ω := Ω, m := m, P := P, pr := pr, Y := X T, S := noisePart (x n) X ht
              my := (w.paths.adapted T).mono (F.le _) le_rfl
              ms := noise_meas w.paths.adapted ht
              law := Shift.white_from_state sol T
              inc := enlarge s.2 ((p (mem_range_self n)).trans (le_max_left L 0))
              fixed := (gaussian_continuous w ht).fixed }⟩
  · obtain ⟨H,q,ph,uh,pq,uq,good⟩ := stable_exponents e
    obtain ⟨L,p⟩ := (((jump_cont e h T q H).tendsto y).comp tx).bddAbove_range
    refine ⟨q,H,max L 0,zero_lt_one.trans_le pq,good,le_max_right _ _,?_⟩
    intro n
    obtain ⟨Ω,m,P,pr,F,c,r,D,X,u,sol⟩ := Theory15.jump_full.{0} (b := e) h (x n)
    have w := Discount.as_jump sol
    have s := stable_spatial w ht pq uq ph uh
    refine ⟨{ Ω := Ω, m := m, P := P, pr := pr, Y := X T, S := noisePart (x n) X ht
              my := (w.paths.adapted T).mono (F.le _) le_rfl
              ms := noise_meas w.paths.adapted ht
              law := Shift.jump_from_state sol T
              inc := enlarge s.2 ((p (mem_range_self n)).trans (le_max_left L 0))
              fixed := (stable_continuous w ht).fixed }⟩

theorem noise_control (pq : 0 < q) (good : 1 < H*q) (pl : 0 ≤ L)
    {J : ℕ} {η : ℝ} (pη : 0 < η) {ε : ℝ≥0∞} (ep : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      {P : Measure Ω} {S : ℝ → Ω → ℝ},
      SHEClosed.Actual.Regularity.modulus P S q H L →
      P {ω | ∃ x z, |x| < (J:ℝ) ∧ |z| < (J:ℝ) ∧ dist x z < δ ∧
        η < dist (version S x ω) (version S z ω)} ≤ ε := by
  obtain ⟨r,pr,ur,ratio⟩ := get_rate pq good
  obtain ⟨N,tail⟩ := tail_union (by positivity : 0 ≤ 2*(J:ℝ)*L^q)
    (by positivity) ratio ep
  obtain ⟨n,hn,w⟩ := small_grid pr ur pη N
  refine ⟨(1/2:ℝ)^n,by positivity,?_⟩
  intro Ω m P S h
  let bad (m) := {ω | ¬ uniformStep J m r (fun x => S x ω)}
  refine (measure_mono ?_).trans (tail P bad (many_edges h pq pl pr J))
  rintro ω ⟨x,z,hx,hz,lt,fail⟩
  by_contra no
  have edges : ∀ m ≥ n, uniformStep J m r (fun x => S x ω) :=
    fun m hm => Classical.byContradiction fun ne => no ⟨m,hn.trans hm,ne⟩
  let f := fun y => S y ω
  have dx := (scale_limit pr.le ur hx edges).2
  have dz := (scale_limit pr.le ur hz edges).2
  have dxz := across (edges n le_rfl) hx hz lt pr.le
  rw [dist_comm] at dx
  exact fail.not_ge (((dist_triangle (modification f x) (atLevel f n z) (modification f z)).trans
    (add_le_add ((dist_triangle _ (atLevel f n x) _).trans (add_le_add dx dxz)) dz)).trans w.le)

end SHEUnified.Group12.Slice
end

#check SHEUnified.Group12.Slice.mass_moments
#print axioms SHEUnified.Group12.Slice.mass_moments
#check SHEUnified.Group12.Slice.prefactor_cont
#print axioms SHEUnified.Group12.Slice.prefactor_cont
#check SHEUnified.Group12.Slice.predict_cont
#print axioms SHEUnified.Group12.Slice.predict_cont
#check SHEUnified.Group12.Slice.white_cont
#print axioms SHEUnified.Group12.Slice.white_cont
#check SHEUnified.Group12.Slice.jump_cont
#print axioms SHEUnified.Group12.Slice.jump_cont
#check SHEUnified.Group12.Slice.actual_frames
#print axioms SHEUnified.Group12.Slice.actual_frames
#check SHEUnified.Group12.Slice.noise_control
#print axioms SHEUnified.Group12.Slice.noise_control
