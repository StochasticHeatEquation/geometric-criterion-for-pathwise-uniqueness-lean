import Unified.Local16.WeightedStopRestrictionSPDE14
import Unified.Theory11.AtomicHilbertClock14

/- The input is a weak solution of the tested SPDE. Every comparison uses its
   original probability, filtration and driver. No estimate for a stable tail
   or restriction/gluing argument is repeated here. -/
noncomputable section
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Unified.Conv
namespace SHEG14.Physical

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {W : WhiteNoise P F} {α : Stable.Index} {D : Stable.MarkedPRM α P F}
  {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {γ : ℝ}
  {τ : Ω → ℝ≥0} {T : ℝ≥0} {w : Restrict.Plane → ℝ}
  {K : ℝ≥0 → Ω → ℝ → Conv.Space} {M N : ℝ≥0 → Ω → Conv.Space}
  {ι : Type*} {b : HilbertBasis ι ℝ Conv.Space}

/-- A representative supplied on any basis agrees with the original
    weak-equation convolution at all times on a common full set. -/
theorem white_original (h : Gaussian.WeakSolution W γ μ X u)
    (j : Tail.Walsh W b (Conv.integrand_pred h.paths.predictable T γ)
      (Conv.weak_gaussian_clock h T) M) :
    (∀ᵐ ω ∂P, Conv.Represents T μ u M ω) ∧
    ∀ J, Tail.Walsh W Conv.basis (Conv.integrand_pred h.paths.predictable T γ)
      (Conv.weak_gaussian_clock h T) J → ∀ᵐ ω ∂P, ∀ t, J t ω = M t ω := by
  obtain ⟨J,k,hr⟩ := Conv.weak_gaussian_mild h T
  refine ⟨?_,fun _ k' => k'.basis_independent j⟩
  filter_upwards [hr,k.basis_independent j] with ω hrep he
  unfold Conv.Represents at hrep ⊢
  rw [he T] at hrep
  exact hrep

theorem jump_original (h : Stable.LocalWeakSolution D γ μ X u)
    (j : Tail.Jump b D (Conv.integrand T γ u) 0 T univ M) :
    (∀ᵐ ω ∂P, Conv.Represents T μ u M ω) ∧
    ∀ J, Tail.Jump Conv.basis D (Conv.integrand T γ u) 0 T univ J →
      ∀ᵐ ω ∂P, ∀ t, J t ω = M t ω := by
  obtain ⟨J,k,hr⟩ := Conv.weak_stable_mild h T
  have l := j.changeBasis (Conv.integrand_pred h.paths.predictable T γ) MeasurableSet.univ
    (Conv.weak_stable_clock h T) Conv.basis
  refine ⟨?_,fun _ k' => k'.unique l⟩
  filter_upwards [hr,k.unique l] with ω hrep he
  unfold Conv.Represents at hrep ⊢
  rw [he T] at hrep
  exact hrep

def ReadsDensity (T : ℝ≥0) (τ : Ω → ℝ≥0) (u : Paths.Field Ω) (w : Restrict.Plane → ℝ)
    (V : Conv.Space) (N : ℝ≥0 → Ω → Conv.Space) (ω : Ω) :=
  ∀ᵐ p : Restrict.Plane ∂volume, p ∈ Restrict.strip (τ ω) →
    (V + N T ω : Conv.Space) p = w p * (u p.1.toNNReal ω p.2 : ℝ)

def Initial (T : ℝ≥0) (μ : FiniteMeasure ℝ) (w : Restrict.Plane → ℝ) (V : Conv.Space) :=
  ∀ᵐ p : Restrict.Plane ∂volume, p ∈ Restrict.strip T → V p = w p * Conv.init T μ p

theorem start_of_initial {V : Conv.Space} (hv : Initial T μ w V) (M : ℝ≥0 → Ω → Conv.Space) :
    Restrict.Start P T w (fun _ => Conv.init T μ) (fun _ => V)
      (fun ω => Conv.init T μ + M T ω) M :=
  ae_of_all _ fun _ => ⟨rfl,hv⟩

theorem initial_of_mem
    (hw : MemLp ((Restrict.strip T).indicator (fun p => w p * Conv.init T μ p)) 2 volume) :
    Initial T μ w (hw.toLp _) := by
  filter_upwards [hw.coeFn_toLp] with p hp hs
  rw [hp,indicator_of_mem hs]

/-- Arbitrary locally bounded output weight. K can be singular at the
    terminal time. Only its own clock has to be supplied. -/
theorem white_weighted (h : Gaussian.WeakSolution W γ μ X u)
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : ∀ᵐ ω ∂P, τ ω ≤ T)
    (hw : Measurable w) (he : Restrict.BoundedEarly T w)
    {V : Conv.Space} (hv : Initial T μ w V)
    (hm : Restrict.Match T τ w (Conv.integrand T γ u) K)
    {pk : Tail.Pred F K} {fk : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞}
    (l : Tail.Walsh W b pk fk N) :
    ∀ᵐ ω ∂P, ReadsDensity T τ u w V N ω := by
  obtain ⟨J,j,hj⟩ := Conv.weak_gaussian_mild h T
  have h0 := Restrict.walsh hs ht hw he (start_of_initial hv J) hm j l
  filter_upwards [ht,hj,h0] with ω hτ hrep eq
  exact physical_read (τ:=τ) (w:=w) (V:=fun _ => V) (N:=N) hτ hrep eq

theorem jump_weighted (h : Stable.LocalWeakSolution D γ μ X u)
    (ht : ∀ᵐ ω ∂P, τ ω ≤ T) (hw : Measurable w) (he : Restrict.BoundedEarly T w)
    {V : Conv.Space} (hv : Initial T μ w V)
    (hm : Restrict.Match T τ w (Conv.integrand T γ u) K)
    (pk : Tail.Pred F K) (fk : ∀ᵐ ω ∂P, Tail.clock α.val 0 T K ω ≠ ∞)
    (l : Tail.Jump b D K 0 T univ N) :
    ∀ᵐ ω ∂P, ReadsDensity T τ u w V N ω := by
  obtain ⟨J,j,hj⟩ := Conv.weak_stable_mild h T
  have h0 := Restrict.jump ht hw he (start_of_initial hv J) hm
    (Conv.integrand_pred h.paths.predictable T γ) (Conv.weak_stable_clock h T) pk fk j l
  filter_upwards [ht,hj,h0] with ω hτ hrep eq
  exact physical_read (τ:=τ) (w:=w) (V:=fun _ => V) (N:=N) hτ hrep eq

theorem white_stopped (h : Gaussian.WeakSolution W γ μ X u)
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : ∀ᵐ ω ∂P, τ ω ≤ T) :
    let K := stopped τ (Conv.integrand T γ u)
    ∃ (pk : Tail.Pred F K) (fk : ∀ᵐ ω ∂P, Tail.clock 2 0 T K ω ≠ ∞) (N : ℝ≥0 → Ω → Conv.Space),
      Tail.Walsh W Conv.basis pk fk N ∧
      (∀ᵐ ω ∂P, ReadsDensity T τ u (fun _ => 1) (Conv.init T μ) N ω) ∧
      (∀ q : ℝ, 1 ≤ q → Noise.Estimates P F N K T 2 q (ENNReal.ofReal (Tail.gaussConst q))) ∧
      (∀ {κ : Type*} (e : HilbertBasis κ ℝ Conv.Space) J,
        Tail.Walsh W e pk fk J → ∀ᵐ ω ∂P, ∀ t, N t ω = J t ω) := by
  dsimp only
  have pk := stopped_pred (Conv.integrand_pred h.paths.predictable T γ) hs
  have fk := actual_finite h.paths.predictable (a:=2) (γ:=γ) (by norm_num) τ h.global_clock T
  obtain ⟨N,l⟩ := Tail.walsh_exists Conv.basis W pk fk
  refine ⟨pk,fk,N,l,?_,fun _ hq => Noise.walsh l hq,by intro κ e J j; exact l.basis_independent j⟩
  exact white_weighted h hs ht measurable_const (fun _ _ _ => ⟨1,zero_le_one,
    fun _ _ => (abs_one : |(1:ℝ)| = 1).le⟩)
    (ae_of_all _ fun _ _ => (one_mul _).symm) (stopped_match τ T γ u) l

theorem jump_stopped (h : Stable.LocalWeakSolution D γ μ X u)
    (hs : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (ht : ∀ᵐ ω ∂P, τ ω ≤ T) :
    let K := stopped τ (Conv.integrand T γ u)
    ∃ N, Tail.Jump Conv.basis D K 0 T univ N ∧
      Tail.Pred F K ∧ (∀ᵐ ω ∂P, Tail.clock α.val 0 T K ω ≠ ∞) ∧
      (∀ᵐ ω ∂P, ReadsDensity T τ u (fun _ => 1) (Conv.init T μ) N ω) ∧
      (∀ q : ℝ, 1 ≤ q → q < α.val → Noise.Estimates P F N K T α.val q
        (ENNReal.ofReal (Tail.stableConst (Stable.finiteConstant α).toReal α.val q))) ∧
      (∀ {κ : Type*} (e : HilbertBasis κ ℝ Conv.Space) J,
        Tail.Jump e D K 0 T univ J → ∀ᵐ ω ∂P, ∀ t, N t ω = J t ω) := by
  dsimp only
  have pk := stopped_pred (Conv.integrand_pred h.paths.predictable T γ) hs
  have fk := actual_finite h.paths.predictable (γ:=γ) (zero_lt_one.trans α.property.1)
    τ h.global_clock T
  obtain ⟨N,l⟩ := Tail.jump_exists Conv.basis D pk MeasurableSet.univ fk
  refine ⟨N,l,pk,fk,?_,fun _ hq hqa => Noise.jump l pk MeasurableSet.univ hq hqa,
    by intro κ e J j; exact l.unique (j.changeBasis pk MeasurableSet.univ fk Conv.basis)⟩
  exact jump_weighted h ht measurable_const (fun _ _ _ => ⟨1,zero_le_one,
    fun _ _ => (abs_one : |(1:ℝ)| = 1).le⟩)
    (ae_of_all _ fun _ _ => (one_mul _).symm) (stopped_match τ T γ u) pk fk l

end SHEG14.Physical
