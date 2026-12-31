import Unified.Laplace30.OrderSemigroup
import SignedBound27

/-! The signed equation of L27 on the push-forward of the actual
time/sample product. We use it for the original forward coefficient.
The dual cutoff is 1/(n+1). -/
open MeasureTheory ProbabilityTheory Filter Set Real
open Unified.Theory14.Dual (Model)
open SHEUnified.R3 (Start)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
open Hit27.Reaction (signed signed_abs Matches Equation rate_signed)
open Theory13.DC30 (Law)
set_option maxHeartbeats 440000
variable {D : Finset ℤ} {L : Model D} {ξ γ B δ a b : ℝ} {T : ℝ≥0}
    {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} {R : Measure Λ} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    {X : ℝ → Ω → Profile} {V : ℝ → Λ → Profile}

theorem cone_meas (D : Finset ℤ) : MeasurableSet (cone D) := by
  simp only [cone,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_pi_apply i)

theorem occupation (L : Model D) {d : ℝ → ℝ}
    (hx : Law P D T X) (hv : Law R D T V)
    (mx : Measurable (Function.uncurry X)) (mv : Measurable (Function.uncurry V))
    (md : Measurable d)
    (hδ : 0 < δ) (hB : 0 < B)
    (hb : ∀ r : ℝ, 0 ≤ r → r^L.α * exp (-L.l*r) ≤ B)
    (hr : ∀ r : ℝ, 0 ≤ r → |d r| ≤ δ*r^L.α)
    (eq : a-b = ∫ t in (0:ℝ)..(T:ℝ), ∫ z, signed L d (X t z.1)
      (V ((T:ℝ)-t) z.2) ∂P.prod R) : Equation L T d a b := by
  let G : ℝ × Ω × Λ → Profile × Profile :=
    fun z => (X z.1 z.2.1,V ((T:ℝ)-z.1) z.2.2)
  let J := (volume.restrict (Ioc 0 (T:ℝ))).prod (P.prod R)
  let occ := J.map G
  have mg : Measurable G := (mx.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (mv.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd.snd))
  have pc : MeasurableSet {p : Profile × Profile | p.1 ∈ cone D ∧ p.2 ∈ cone D} :=
    (cone_meas D).prod (cone_meas D)
  have pos : ∀ᵐ p ∂occ, p.1 ∈ cone D ∧ p.2 ∈ cone D := by
    refine (ae_map_iff mg.aemeasurable pc).mpr ?_
    refine (Measure.ae_prod_iff_ae_ae (mg pc)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((Measure.quasiMeasurePreserving_fst (ν:=R)).ae
      (hx.positive t ⟨ht.1.le,ht.2⟩)).and
        ((Measure.quasiMeasurePreserving_snd (μ:=P)).ae
          (hv.positive ((T:ℝ)-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1.le⟩))
  have mf : Measurable (fun p : Profile × Profile => signed L d p.1 p.2) := by
    unfold signed Theory14.Dual.laplace
    fun_prop
  have hi : Integrable (fun p : Profile × Profile => signed L d p.1 p.2) occ := by
    refine Integrable.of_bound mf.aestronglyMeasurable (L.l * (D.card * (δ * B))) ?_
    filter_upwards [pos] with p hp
    rw [Real.norm_eq_abs]
    exact signed_abs L d hδ hB hb hr hp.1 hp.2
  refine ⟨occ,inferInstance,?_,pos,hi,?_⟩
  · simp [occ,J,Measure.real,Measure.map_apply mg MeasurableSet.univ,Measure.prod_apply,
      Measure.restrict_apply MeasurableSet.univ]
  · rw [eq,intervalIntegral.integral_of_le T.coe_nonneg]
    unfold occ
    rw [integral_map mg.aemeasurable mf.aestronglyMeasurable]
    exact (integral_prod _ (hi.comp_measurable mg)).symm

variable {Z : Profile → ℝ → Ω → Profile} {f : Start D}
    {V₀ W₀ : Family L} {x : Profile}

theorem original_matches (hξ : 0 < ξ) (hg : 0 < γ) (α b : ℝ) :
    Matches ξ α γ b (Theory13.exponent ξ γ α) :=
  ⟨fun _ hr => Real.rpow_nonneg (gap_nn hξ hg hr) _,fun _ _ => le_rfl,fun _ _ _ => rfl⟩

theorem occupation_original (hξ : 0 < ξ) (ha' : L.α ≤ 2)
    (hg : 1/L.α ≤ γ) (hu : γ < 1) (hκ : Represents L.κ ξ L.α γ)
    (n : ℕ) (hc : L.ε = cutoff n) (hx : x ∈ cone D)
    (h : Evolution P D L.l ξ γ L.α L.e T Z) (hs : Strong L V₀ W₀)
    (c : Comparison P L ξ γ T Z f) :
    Equation L T (fun r => Theory13.exponent ξ γ L.α r - Unified.Laplace30.truncated L.κ n r)
      (forward P D L.l T Z f.val x) (dualValue L T f V₀ x) := by
  have ha0 := zero_lt_one.trans L.hα
  have hg0 := lt_of_lt_of_le (by positivity : 0 < 1/L.α) hg
  have rep : Unified.Laplace30.Represents L.κ ξ L.α γ :=
    ⟨hκ.support,hκ.moment,hκ.identity⟩
  have rep' : Theory13.DC30.Represents L.κ ξ γ L.α := fun r hr =>
    ⟨(hκ.identity r hr).1,(hκ.identity r hr).2.symm⟩
  obtain ⟨C,hC,hb⟩ := power_exp_bound L.hl ha0
  refine occupation L (h.law x hx) (dual_law hs f T) (h.moment x hx).joint
    (dual_moment hs f T).joint ?_ (δ:=4 * ((n:ℝ)+1)^(-(L.α-γ*L.α))) (by positivity)
    hC hb (fun _ hr => rate_signed rep hξ L.hα ha' hg0 hu n
      (original_matches hξ hg0 _ _) hr) ?_
  · have hm : Measurable (Theory13.exponent ξ γ L.α) := by
      unfold Theory13.exponent
      fun_prop
    exact hm.sub (Theory13.DC30.cut_measurable (cutoff_pos n) rep')
  · rw [compare_dualValue c hs hx]
    unfold defect Theory13.defect Theory13.truncated Theory13.laplace signed
      Theory14.Dual.laplace dualPath
    simp only [hc,neg_mul]
    rfl

theorem finite_error (hξ : 0 < ξ) (ha' : L.α ≤ 2)
    (hg : 1/L.α ≤ γ) (hu : γ < 1) (hκ : Represents L.κ ξ L.α γ)
    (n : ℕ) (hc : L.ε = cutoff n) (ht : 0 < T)
    (h : Evolution P D L.l ξ γ L.α L.e T Z) (hs : Strong L V₀ W₀)
    (hd : DualDynkin L T f) (hB : 0 < B)
    (hb : ∀ r : ℝ, 0 ≤ r → r^L.α * exp (-L.l*r) ≤ B)
    (hx : x ∈ cone D) :
    |forward P D L.l T Z f.val x - dualValue L T f V₀ x| ≤
      4 * (T:ℝ) * L.l * D.card * B * ((n:ℝ)+1)^(-(L.α*(1-γ))) := by
  have hg0 : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans L.hα)) hg
  have rep : Unified.Laplace30.Represents L.κ ξ L.α γ :=
    ⟨hκ.support,hκ.moment,hκ.identity⟩
  have eq := occupation_original hξ ha' hg hu hκ n hc hx h hs
    (comparison_of_dynamics ha' hξ hg hu ht hκ h f hd)
  refine (Hit27.Reaction.finite_price rep hξ ha' hg hu n
    (original_matches hξ hg0 _ _) hB hb eq).trans_eq ?_
  rw [show L.α-γ*L.α = L.α*(1-γ) by ring]
  ring

end Unified.Laplace30.DualOrder.Lattice
