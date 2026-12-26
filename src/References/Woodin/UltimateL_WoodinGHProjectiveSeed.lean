import UltimateL_WoodinGHGuardedFlip
import UltimateL_WoodinGHRelativeCode
import UltimateL_WoodinGHRealPin
import UltimateL_WoodinGHLimitCapture
import UltimateL_WoodinGHMarkedGraph

/-! A sufficient condition on the target real, not on any decoder: a singleton
definition read using only real quantifiers, bounded set tests and finitely many
ordinal parameters is absolute to every L(A,R). In particular the empty,
genuinely presented parameter already captures this class of reals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private def singletonSlots {n} : Fin (n+1) → Term (n+2) :=
  Fin.cases .newest (fun j => .bound j.succ.succ)
private noncomputable def singletonMatrix {n} (p : Rt_form_m (n+1)) : Formula 1 (n+2) :=
  .conj (.mem .newest (.bound 1)) (rt_lower_m p (.bound 1) (.bound 1) singletonSlots)
private theorem singletonClosed {n} (p : Rt_form_m (n+1)) : (singletonMatrix p).FreeClosed :=
  ⟨⟨rfl,rfl⟩,rt_lower_closed_l p _ _ _ rfl rfl (Fin.cases rfl (fun _ => rfl))⟩
private noncomputable def singletonSchema {n} (p : Rt_form_m (n+1)) : UnarySchema (n+1) :=
  ⟨closedₛ[singletonClosed p] singletonMatrix p⟩

include Z in
theorem gh_real_singleton_from_od {w R x : M.Domain} (real : Baire_d I w R)
    (xr : M.mem x R) {n} {u : Fin n → M.Domain} (od : ∀ i, Od_d (u i))
    (p : Rt_form_m (n+1)) (pin : ∀ y, M.mem y R → (Rt_truth_d R R p (Fin.cases y u) ↔ y=x)) :
    Od_d (M := M) x := by
  let ρ : Env M (n+1) := ⟨Fin.cases R u,fun _ => R⟩
  have sat y : (singletonSchema p).denote ρ y ↔ M.mem y R ∧ Rt_truth_d R R p (Fin.cases y u) := by
    simp only [singletonSchema,schema_eval,singletonMatrix,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rt_lower_sat_l Z.1]
    have eq : (fun i => (singletonSlots i).eval (ρ.push y)) = Fin.cases y u :=
      funext (Fin.cases rfl (fun _ => rfl))
    exact and_congr Iff.rfl (Iff.of_eq (congrArg (Rt_truth_d R R p) eq))
  have params : ∀ i, Od_d (ρ.bound i) := Fin.cases (gh_baire_od Z real) od
  apply (ob_ordinal_parameter_l Z (real.1.isOrdinal K)).mp
  exact ob_closed_l Z w (singletonSchema p) ρ (fun i => ob_of_od_l Z w (params i)) fun y =>
    (sat y).trans ⟨fun h => (pin y h.1).mp h.2,fun e => e.symm ▸ ⟨xr,(pin x xr).mpr rfl⟩⟩

include Z in
theorem gh_real_singleton_in_seed {w R x A S : M.Domain} (real : Baire_d I w R)
    (xr : M.mem x R) (t : Seed (M := M) A R S) {n} {u : Fin n → M.Domain}
    (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (pin : ∀ y, M.mem y R → (Rt_truth_d R R p (Fin.cases y u) ↔ y=x)) :
    ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M := relativeModel Z S) y := by
  let L := relativeModel Z S
  let D := la_model_zf_l S Z t.transitive
  let j := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let U := t.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z D j (r := U) real
  let a (i) : L.Domain := ⟨u i,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive (ord i)⟩
  have oa i : L.IsOrdinal (a i) :=
    (KP.kp_ord_image_l (ZF.modelsKP D) K e.map e.inj e.full).mpr (ord i)
  obtain ⟨s,sU,eq⟩ := (e.full U x).mp xr
  refine ⟨s,eq,gh_real_singleton_from_od D hv sU (u := a) (fun i => hod_od_l (hod_ordinal_l D (oa i))) p ?_⟩
  intro y hy
  have moved := rt_truth_of_full_real_set e (A:=U) (R:=U) p (Fin.cases y a)
  have vals : e.map ∘ Fin.cases y a = Fin.cases (e.map y) u :=
    funext (Fin.cases rfl (fun _ => rfl))
  rw [vals] at moved
  exact moved.trans ((pin (e.map y) (e.mem.mpr hy)).trans ⟨fun h => e.inj (h.trans eq.symm),fun h => h ▸ eq⟩)

include Z in
theorem gh_presented_empty_captures_singleton {w R x θ : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ) (xr : M.mem x R)
    {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (pin : ∀ y, M.mem y R → (Rt_truth_d R R p (Fin.cases y u) ↔ y=x)) :
    ∃ A S, (∀ b, ¬ M.mem b A) ∧ GhPresented Z w R θ A ∧ Seed (M := M) A R S ∧
      ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M := relativeModel Z S) y := by
  obtain ⟨z,hz⟩ := KP.exists_empty K
  obtain ⟨S,t⟩ := seed_exists Z z R
  exact ⟨z,S,hz,gh_presented_empty Z real ad dc th hz,t,gh_real_singleton_in_seed Z real xr t ord p pin⟩

include Z in
/-- Ready-at is geometric for member-full maps. Its test is in the
model on the members of the carrier, where the map is surjective. -/
theorem gh_ready_up {L : Structure.{0}} (D : L.Models ZF) (e : FullMap L M)
    {s y : L.Domain} (tr : L.TransitiveSet y) (sy : L.mem s y)
    (inside : GhReadyAt (M:=L) s y sy) : GhReadyAt (M:=M) (e.map s) (e.map y) (e.mem.mpr sy) := by
  let L' := rt_model_l y ⟨⟨s,sy⟩⟩
  let M' := rt_model_l (e.map y) ⟨⟨e.map s,e.mem.mpr sy⟩⟩
  let i (z : L'.Domain) : M'.Domain := ⟨e.map z.val,e.mem.mpr z.property⟩
  have onto : Function.Surjective i := by
    intro b
    obtain ⟨a,h,eq⟩ := (e.full y b.val).mp b.property
    exact ⟨⟨a,h⟩,Subtype.ext eq⟩
  let ρ : Env L' 1 := ⟨fun _ => ⟨s,sy⟩,fun _ => ⟨s,sy⟩⟩
  have moved := formula_image_l i onto (fun _ _ => e.mem.symm) (ghReady_m .newest) ρ
  apply (ghReady_sat_l (rt_model_ext_l Z.1 (image_transitive_l e.map e.full tr) _) (image_env_l i ρ) .newest).mp
  exact moved.mp ((ghReady_sat_l (rt_model_ext_l D.1 tr _) ρ .newest).mpr inside)

include Z in
set_option maxHeartbeats 1000000 in
/-- The seed, the ready carrier and the actual internal surjection all
survive the move into the ambient universe. Neither a presented decoder
nor an ambient construction of all sets from this seed is required. -/
theorem gh_real_seed_carrier {w R A S x : M.Domain} (real : Baire_d I w R)
    (t : Seed (M:=M) A R S) (sub : M.MemberSubset A R) (xr : M.mem x R)
    (caught : ∃ y : (relativeModel Z S).Domain, y.val=x ∧ Od_d (M:=relativeModel Z S) y) :
    ∃ Y F, M.TransitiveSet Y ∧ M.IsSetFunctionFromTo I F R Y ∧
      M.IsSetSurjectiveOnto I F R Y ∧ DefinedOn (M:=M) Y x ∧
      ∃ sy : M.mem S Y, GhReadyAt (M:=M) S Y sy := by
  obtain ⟨x',rfl,od⟩ := caught
  let L := relativeModel Z S
  let D := la_model_zf_l S Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let U := t.real Z
  let a : L.Domain := ⟨A,t.contains_left Z⟩
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z D (la_inner_l Z t.transitive) (r:=U) real
  obtain ⟨s,ss⟩ := seed_exists D a U
  have eq : s.val=S := (ss.image Z D (la_inner_l Z t.transitive)).unique Z t
  have all : ∀ y : L.Domain, La_d s y := by
    have eq' : s = (⟨S,la_seed_l S (ZF.models_kpi_l Z)⟩ : L.Domain) := Subtype.ext eq
    rw [eq']
    exact la_model_all_l Z t.transitive
  obtain ⟨θ,th⟩ := theta_exists D U
  obtain ⟨_,Y,F,_,_,lev,fn,onto,law,_,sy,ready⟩ := gh_select_od_limit D (A:=a) hv th
    (fun b h => sub b.val h) ss all xr od
  have tr := ja_transitive_l s (ZF.models_kpi_l D) ss.transitive lev.2
  refine ⟨Y.val,F.val,image_transitive_l e.map e.full tr,
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fn,
    ?_,definedOn_image Z D e law,?_⟩
  · intro b h
    obtain ⟨c,hc,rfl⟩ := (e.full Y b).mp h
    obtain ⟨j,hj,jc⟩ := onto c hc
    exact ⟨e.map j,e.mem.mpr hj,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP D)) Z.1 _ _ _).mp jc⟩
  · have up : ∃ h : M.mem (e.map s) (e.map Y), GhReadyAt (M:=M) (e.map s) (e.map Y) h :=
      ⟨e.mem.mpr sy,gh_ready_up Z D e tr sy ready⟩
    simpa only [show e.map s=S from eq] using up

include Z in
/-- Actual marked graph obtained using the *fixed* empty parameter for
a real of the stated complexity. Presentation of the graph is not claimed. -/
theorem gh_singleton_empty_seed_graph {w R θ x f g : M.Domain} (real : Baire_d I w R)
    (ad : AD_d I) (dc : Dc_d I w) (th : Theta I R θ)
    (idx : Kc_index_d I w f g) (choice : Rcc_d I w R) (xr : M.mem x R)
    {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (pin : ∀ y, M.mem y R → (Rt_truth_d R R p (Fin.cases y u) ↔ y=x)) :
    ∃ A S Y G E P, (∀ b, ¬ M.mem b A) ∧ GhPresented Z w R θ A ∧ Seed (M:=M) A R S ∧
      Wc_map_d R P Y G ∧ (∀ a b u v, Rd_entry_d a u G → Rd_entry_d b v G → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
      GhMarked Z w R f g P ∧ DefinedOn (M:=M) Y x ∧ ∃ sy : M.mem S Y, GhReadyAt (M:=M) S Y sy := by
  obtain ⟨A,S,hz,pres,t,caught⟩ := gh_presented_empty_captures_singleton Z real ad dc th xr ord p pin
  obtain ⟨Y,F,tr,fn,onto,df,sy,ready⟩ := gh_real_seed_carrier Z real t (fun a h => (hz a h).elim) xr caught
  obtain ⟨q,pair,tc⟩ := t
  have all : M.MemberSubset R Y := tr R (tr S sy R (tc.1 q tc.2.1 R ((pair R).mpr (.inr rfl))))
  obtain ⟨G,gn,go,tag⟩ := gh_marked_surjection Z real idx all fn onto
  obtain ⟨E,P,_,_,read,edge,wf⟩ := gh_forward_code Z real idx tr gn go
  refine ⟨A,S,Y,G,E,P,hz,pres,⟨q,pair,tc⟩,wf,edge,read,?_,df,sy,ready⟩
  intro b j a br bj ar
  obtain ⟨c,_,ac⟩ := gn.2.2 a ar
  exact (edge j a b c (tag b j br bj) ac).trans (gh_column_query_iff Z real choice all wf edge ac br).symm

include Z in
/-- In the actual top-Γ/pointwise interpretation, the R seed already
works. No AD, degree comparison, or homogeneity of the marked graph is used. -/
theorem gh_pin_capture_in_gamma {w R Γ x : M.Domain} (real : Baire_d I w R)
    (top : TopGamma (M:=M) w R Γ) (xr : M.mem x R)
    {n} {u : Fin n → M.Domain} (ord : ∀ i, M.IsOrdinal (u i)) (p : Rt_form_m (n+1))
    (pin : ∀ y, M.mem y R → (Rt_truth_d R R p (Fin.cases y u) ↔ y=x)) :
    RealCapture Z R Γ x := by
  obtain ⟨S,t⟩ := seed_exists Z R R
  exact (capture_iff_od Z real xr).mpr ⟨R,S,(top R).mpr ⟨fun _ => id,real_ub Z w R⟩,t,
    gh_real_singleton_in_seed Z real xr t ord p pin⟩

#print axioms gh_pin_capture_in_gamma
#print axioms gh_real_singleton_in_seed
#print axioms gh_singleton_empty_seed_graph
#print axioms gh_real_seed_carrier
end UltimateL.Intro.RankMarker
