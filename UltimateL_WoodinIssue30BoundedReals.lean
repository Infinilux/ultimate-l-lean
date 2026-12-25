import UltimateL_WoodinIssue30ImageOfNamed
/-!
# Steel 6.5 input: exact bounded-tower check-name reals, same G and K

Only old coordinates and the internal set G occur in the final reading.
No new collapse generic is postulated.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

noncomputable def realQuestions := [acceptQ,nameQ] ++ digitQuestions ++ asks seedReading

namespace SmallFactor
variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}
variable (s : SmallFactor D Λ V b R ψ)

def CheckReal (x : M.Domain) : Prop :=
  ∃ (t : s.stages.Stage) (a J τ : D.left.Domain),
    Generic_d D.left t.Q t.R t.Q (fun c => M.mem c.val s.G ∧ D.left.mem c t.Q) ∧
    M.mem a.val s.G ∧ D.left.mem a t.Q ∧
    D.left.IsCartesianProduct (kp_pair_l s.native) J D.wLeft D.wLeft ∧
    Ck_bound_d (M:=D.left) t.Q a J τ ∧ Name_d D.left t.Q τ ∧
    ∀ i : D.left.Domain, M.mem i.val w → ∀ j : D.left.Domain, M.mem j.val w →
      (Rd_entry_d (M:=M) i.val j.val x ↔
        ∃ c : D.left.Domain, M.mem c.val s.G ∧ D.left.mem c t.Q ∧
          Accept (M:=D.left) a τ i j c)

theorem source_omega (hw : M.IsOmega w) : s.stages.n = D.wLeft := by
  apply s.ground.inj
  exact s.stages.parameters.1.trans (D.ground.unique_l (D.ground.omega_l Z hw) (s.gp D.wLeft))

theorem num (hw : M.IsOmega w) (i : D.left.Domain) (iw : M.mem i.val w) : s.π i = i.val :=
  D.ground.unique_l (s.gp i) (all_numbers (C:=C) hw D.ground i.val iw)

theorem same_reading (hw : M.IsOmega w) (x : M.Domain) :
    s.stages.Named x ↔ s.CheckReal x := by
  have eq := s.source_omega hw
  have rwG : (fun c : D.left.Domain => M.mem c.val s.G) = TraceFilter C w V X s.π :=
    funext fun c => propext (s.selected c)
  have iw (i : D.left.Domain) : D.left.mem i s.stages.n ↔ M.mem i.val w := by
    rw [eq]
    rfl
  constructor
  · rintro ⟨t,a,J,τ,ag,aq,prod,bd,val,law⟩
    have gen := t.generic
    rw [← rwG] at gen
    refine ⟨t,a,J,τ,gen,(s.selected a).mpr ag,aq,eq ▸ prod,bd,val,?_⟩
    intro i hi j hj
    have read := law i ((iw i).mpr hi) j ((iw j).mpr hj)
    unfold TraceStages.Hit at read
    rw [s.num hw i hi,s.num hw j hj,← rwG] at read
    exact read
  · rintro ⟨t,a,J,τ,_,ag,aq,prod,bd,val,law⟩
    refine ⟨t,a,J,τ,(s.selected a).mp ag,aq,eq.symm ▸ prod,bd,val,?_⟩
    intro i hi j hj
    unfold TraceStages.Hit
    rw [s.num hw i ((iw i).mp hi),s.num hw j ((iw j).mp hj),← rwG]
    exact law i ((iw i).mp hi) j ((iw j).mp hj)

theorem exact_reals {θ H χ L B : M.Domain} (p : Prepared C w Λ V θ H b χ L B X)
    (q : OnStages Φ) (qr : ∀ c ∈ realQuestions, c ∈ Φ)
    (im : Image C w Λ H X Y) (ey : Bh_elem_d I w H Y) (sub : M.MemberSubset X Y)
    (x : M.Domain) (real : Fn0_d (M:=M) w w x) :
    M.mem x D.K ↔ s.CheckReal x := by
  have a : acceptQ ∈ Φ := qr _ (by simp [realQuestions])
  have n : nameQ ∈ Φ := qr _ (by simp [realQuestions])
  have d : ∀ c ∈ digitQuestions, c ∈ Φ := fun c h => qr c (by simp [realQuestions,h])
  have h : ∀ c ∈ asks seedReading, c ∈ Φ := fun c h => qr c (by simp [realQuestions,h])
  rw [same_tower_reals D p.omega x real,← s.same_reading p.omega]
  exact ⟨s.stages.named_of_image p s.ground q d n im ey sub,
    s.stages.image_of_named p s.ground s.factor q a h im sub real⟩

end SmallFactor

theorem bounded_reals (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ)
    (wl : M.mem w Λ) (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) :
    ∃ R : List Request, ∀ (pack : M.Domain) (extra : List Lr_formula),
      let F := reflectList R (towerQuestions ++ (realQuestions ++ extra))
      ∃ θ H χ L B X Y, Prepared C w Λ V θ H b χ L B X ∧ M.mem pack X ∧
        Bh_elem_d I w H Y ∧ M.CardinalLessOrEqual I Y w ∧ M.MemberSubset X Y ∧
        Image C w Λ H X Y ∧ ∃ (D : Collapses C w X Y F) (s : SmallFactor D Λ V b R ψ)
          (Q : D.right.Domain), Formula.satisfies
            (⟨fun i => [D.wRight,Q].get i,fun _ => Q⟩ : Env D.right 2) actual_m ∧
          ∀ z, M.mem z Q.val ↔ Fn0_d (M:=M) w w z ∧ s.CheckReal z := by
  obtain ⟨R,build⟩ := prepared_factor C hw lim wl rank cond cof ψ
  refine ⟨R,?_⟩
  intro pack extra F
  obtain ⟨θ,H,χ,L,B,X,Y,p,px,ey,small,sub,im,_,D,⟨s⟩⟩ := build pack (realQuestions ++ extra)
  have qt : ∀ q ∈ towerQuestions, q ∈ F :=
    fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))))
  have qs : OnStages F := fun q h => qt q (List.mem_append.mpr (.inr h))
  have qr : ∀ q ∈ realQuestions, q ∈ F :=
    fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h)))))))
  obtain ⟨Q,act,mem⟩ := D.real_trace hw (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine ⟨θ,H,χ,L,B,X,Y,p,px,ey,small,sub,im,D,s,Q,act,?_⟩
  intro z
  rw [mem]
  exact ⟨fun h => ⟨h.2,(s.exact_reals p qs qr im ey sub z h.2).mp h.1⟩,
    fun h => ⟨(s.exact_reals p qs qr im ey sub z h.1).mpr h.2,h.1⟩⟩

#print axioms bounded_reals
#print axioms SmallFactor.exact_reals
end UltimateL.Intro.WeakCollapse.Steel66
