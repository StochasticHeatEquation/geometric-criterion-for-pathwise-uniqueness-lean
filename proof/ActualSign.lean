import Elevate
import SHEUnified.R1.PaperKernel
open CertBoxes Finset Set MeasureTheory Real SHEUnified.R1
noncomputable section
namespace CertSign
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

def A (b : Box) : ℝ := Xhi b * (2000-(b.lo:ℝ)) + 3000000*b.lo
def B (b : Box) : ℝ := Xhi b * (2000-(b.lo:ℝ))
def ctrl (b : Box) (i : ℕ) : ℝ := J b i / (2:ℝ)^38
def actualJ (b : Box) := poly (ctrl b)

theorem coef_eq (b : Box) (i : ℕ) :
    coef (ctrl b) (A b) (B b) i = (delta b i:ℝ)/2^38 := by
  unfold coef ctrl delta A B
  by_cases hi : i = 0
  · subst i; simp; ring
  · simp only [ite_eq_right hi]
    push_cast
    ring

theorem nonneg_basis {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (n i : ℕ) : 0 ≤ basis n i v := by
  have hv0 := hv.1
  have hv1 := sub_nonneg.mpr hv.2
  unfold basis
  positivity

theorem controls (i : ℕ) (hi : i < 35) :
    actualJ (box i) 0 = 0 ∧
    ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ actualJ (box i) v ∧
      B (box i) * D (actualJ (box i)) v ≤ A (box i) * actualJ (box i) v := by
  obtain ⟨hz,_,hg⟩ := signed i hi
  constructor
  · unfold actualJ poly
    apply sum_eq_zero
    intro j _
    by_cases h : j = 0
    · subst j; simp [ctrl,hz]
    · simp [basis,zero_pow h]
  intro v hv
  constructor
  · unfold actualJ poly
    apply sum_nonneg
    intro j hj
    have h : 0 ≤ (J (box i) j:ℝ) := by
      exact_mod_cast (hg j (lt_trans (mem_range.mp hj) (by decide))).1
    exact mul_nonneg (div_nonneg h (by norm_num)) (nonneg_basis hv _ _)
  · have he := elevate (ctrl (box i)) (A (box i)) (B (box i)) v
    have h : 0 ≤ ∑ j ∈ range 19, coef (ctrl (box i)) (A (box i)) (B (box i)) j * basis 18 j v := by
      apply sum_nonneg
      intro j hj
      rw [coef_eq]
      have hc : 0 ≤ (delta (box i) j:ℝ) := by exact_mod_cast (hg j (mem_range.mp hj)).2
      exact mul_nonneg (div_nonneg hc (by norm_num)) (nonneg_basis hv _ _)
    unfold actualJ
    linarith only [h,he]

def InBox (b : Box) (x β : ℝ) : Prop :=
  (Xlo b:ℝ) ≤ 3000000*x ∧ 3000000*x ≤ Xhi b ∧ (b.lo:ℝ) ≤ 1000*β ∧ 1000*β ≤ b.hi

theorem domain (i : ℕ) (hi : i < 35) {x β : ℝ} (h : InBox (box i) x β) :
    x ∈ Icc (1/3:ℝ) (1633/4000) ∧ β ∈ Icc (0:ℝ) (1/2) := by
  have he := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  simp only [guards,Bool.and_eq_true,decide_eq_true_eq] at he
  have hb : (box i).hi ≤ 500 := he.1.1.2.2.2.1
  have h1 : (1000000:ℝ) ≤ Xlo (box i) := by
    exact_mod_cast (show 1000000 ≤ Xlo (box i) from le_max_left _ _)
  have h2 : (Xhi (box i):ℝ) ≤ 1224750 := by
    exact_mod_cast (show Xhi (box i) ≤ 1224750 from min_le_left _ _)
  have h3 : ((box i).hi:ℝ) ≤ 500 := by exact_mod_cast hb
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith [Nat.cast_nonneg (α := ℝ) (box i).lo],by linarith⟩⟩

theorem ratio (i : ℕ) (hi : i < 35) {x β : ℝ} (h : InBox (box i) x β) :
    0 < B (box i) ∧ A (box i) / B (box i) ≤ ((2-β)*x+β)/((2-β)*x) := by
  obtain ⟨⟨hx,_⟩,⟨hb,hu⟩⟩ := domain i hi h
  obtain ⟨_,ht,hl,_⟩ := h
  have hx0 : 0 < x := by linarith
  have h2 : 0 < 2-β := by linarith
  have hp : 0 < B (box i) := mul_pos (by linarith) (by linarith)
  refine ⟨hp,(div_le_div_iff₀ hp (mul_pos h2 hx0)).mpr ?_⟩
  have e : (3000000*x)*(2-β)*((box i).lo:ℝ) ≤
      (Xhi (box i):ℝ)*((2000-(box i).lo:ℝ)*β) := by
    rw [mul_assoc]
    apply mul_le_mul ht _ (by positivity) (by positivity)
    linarith only [hl]
  unfold A B
  linarith only [e]

def integrand (b : Box) (x β v s : ℝ) :=
  paperKernel x β s * shift (D (actualJ b)) v s

theorem integrable (i : ℕ) (hi : i < 35) {x β v : ℝ} (h : InBox (box i) x β)
    (hv : v ∈ Icc (0:ℝ) 1) :
    IntegrableOn (integrand (box i) x β v) (Ioi 0) := by
  obtain ⟨hx,hb⟩ := domain i hi h
  have hc := (paper_kernel_moments (x := x) (β := β) hx hb).1
  have hj : ContDiff ℝ 1 (actualJ (box i)) := smooth _
  have hD : Continuous (D (actualJ (box i))) := by
    have hd' := hj.continuous_deriv le_rfl
    have hj' := hj.continuous
    unfold D
    fun_prop
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (hD.norm.continuousOn (s := Icc (0:ℝ) 1))
  have ha : Continuous (den v) := by unfold den; fun_prop
  have hat : Continuous (arg v) :=
    (continuous_const.mul continuous_exp).div ha (fun s => (den_pos hv s).ne')
  have hs : Continuous (shift (D (actualJ (box i))) v) :=
    ((ha.inv₀ (fun s => (den_pos hv s).ne')).pow 6).mul (hD.comp hat)
  have hk : ContinuousOn (paperKernel x β) (Ioi 0) := by
    apply (Unified.Local19.kernel0_cont (x := x) (β := β) hx hb).congr
    intro s hs'
    exact paper_kernel_eq hx hb hs'
  refine (Integrable.mul_const hc M).mono'
    ((hk.mul hs.continuousOn).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs'
  unfold integrand
  rw [Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have he : 1 ≤ den v s := by
    unfold den
    nlinarith [hv.1,one_le_exp_iff.mpr (le_of_lt hs')]
  have ht : (den v s)⁻¹ ^ 6 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (den_pos hv s).le) (inv_le_one_of_one_le₀ he)
  unfold shift
  rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (den_pos hv s).le) 6)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ht).trans ?_
  exact (Real.norm_eq_abs _).ge.trans (hM ⟨arg v s,arg_mem hv s,rfl⟩)

theorem cert_sign (i : ℕ) (hi : i < 35) :
    actualJ (box i) 0 = 0 ∧
    (Xhi (box i) ≤ 1200000 ∨ 1200000 ≤ Xlo (box i)) ∧
    ∀ x β, InBox (box i) x β → (2-β)*x + β ≤ 1 →
    ∀ v ∈ Icc (0:ℝ) 1, IntegrableOn (integrand (box i) x β v) (Ioi 0) ∧
      0 ≤ actualJ (box i) v - ∫ s in Ioi (0:ℝ), integrand (box i) x β v s := by
  obtain ⟨hz,hc⟩ := controls i hi
  refine ⟨hz,(signed i hi).2.1,?_⟩
  intro x β h _ v hv
  obtain ⟨⟨hx,_⟩,⟨hb,hu⟩⟩ := domain i hi h
  obtain ⟨hp,hle⟩ := ratio i hi h
  have hd : 0 < (2-β)*x := mul_pos (by linarith) (by linarith)
  refine ⟨integrable i hi h hv,?_⟩
  have hr := transfer (add_pos_of_pos_of_nonneg hd hb) hd (smooth (ctrl (box i))) hle
    (fun t ht => (hc t ht).1) (fun t ht => by
      rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (B (box i))]
      exact (hc t ht).2) hv
  have he : paperKernel x β = K ((2-β)*x+β) ((2-β)*x) := by
    funext s
    unfold paperKernel K
    dsimp only
    rw [neg_sub]
  unfold integrand
  rw [he]
  exact hr

theorem complete_sign :
    (∀ x β : ℝ, 1/3 ≤ x → x ≤ 1633/4000 → 0 ≤ β → β ≤ (1-2*x)/(1-x) →
      ∃ i < 35, InBox (box i) x β) ∧
    ∀ i < 35, actualJ (box i) 0 = 0 ∧
    (Xhi (box i) ≤ 1200000 ∨ 1200000 ≤ Xlo (box i)) ∧
    ∀ x β, InBox (box i) x β → (2-β)*x + β ≤ 1 →
    ∀ v ∈ Icc (0:ℝ) 1, IntegrableOn (integrand (box i) x β v) (Ioi 0) ∧
      0 ≤ actualJ (box i) v - ∫ s in Ioi (0:ℝ), integrand (box i) x β v s :=
  ⟨fun _ _ hx hr h0 hy => box_cover hx hr h0 hy,cert_sign⟩
#check complete_sign
#print axioms complete_sign
end CertSign
