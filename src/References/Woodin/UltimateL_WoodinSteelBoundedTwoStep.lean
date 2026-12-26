import UltimateL_WoodinSteelCoveredForcingClass
import UltimateL_RankTransfer
import YesMetaZFC.Model.Forcing.TwoStep.ComposeExtension

/-! A two-step forcing with a low carrier in the first extension has
a presentation in the *original* strength rank, without any bound on the
name of its order.  Its generic extension is the actual iterated model
over the specified ground checks. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.WeakCollapse.ReflectingMeasures
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {B R : M.Domain} (O : Cond_order_d M B R B)
variable {G : M.Domain → Prop} (g : Generic_d M B R B G)
local_alias "E" => extension_l M Z B R B G
local_alias "ZE" => preserves_zf_l O Z g

theorem steel_bounded_two_step
    {w L V : M.Domain} (hw : M.IsOmega w) (wL : M.mem w L) (card : M.IsCardinal I L)
    (rank : V_d I L V) (bV : M.mem B V)
    (j : FullMap M E) (jg : ∀ x, Gval_d M B R B G x (j.map x))
    {Y P Q : E.Domain} (rankY : V_d (kp_pair_l (ZF.modelsKP ZE)) (j.map L) Y)
    (pY : E.mem P Y) (order : Cond_order_d E P Q P) :
    ∃ C S, M.mem C V ∧ M.mem S V ∧ Cond_order_d M C S C ∧
      ∀ H, Generic_d E P Q P H → ∃ K, Generic_d M C S C K ∧
        Miso_over_d (extension_l M Z C S C K) (extension_l E ZE P Q P H)
          (Gval_d M C S C K) (fun x => Gval_d E P Q P H (j.map x)) := by
  obtain ⟨b,gb⟩ := g.inhabited
  obtain ⟨j₀,ck,_,_⟩ := check_map_l O Z g gb
  have same : j₀ = j.map := funext fun x => (gval_check_map_l O Z g gb j₀ ck x (j.map x)).mp (jg x)
  rw [same] at ck
  obtain ⟨A,aV,vA⟩ := (UltimateL.Prelim.cardinal_name_cover Z hw wL card rank bV O g gb
    j.map j.inj j.full ck rankY P).mp pY
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    (show M.IsInfiniteCardinal I w L from ⟨card,ZF.exists_inclusionInjection Z I (card.1.transitive.memberSubset wL)⟩)
  obtain ⟨W,wV,aW,supp⟩ := UltimateL.RankTransfer.small_support Z lim rank (qval_name_l vA) aV
  obtain ⟨T,nT,vT⟩ := value_name_l Q
  let pre : Formula 1 2 := preord_m (.bound 0) (.bound 1)
  have closed : pre.FreeClosed := preord_m_freeClosed _ _ rfl rfl
  have yes := (preord_sat_l ZE.1 (ord_env_l E P Q) (.bound 0) (.bound 1)).mpr ⟨order.refl,order.trans⟩
  obtain ⟨p,hp,force⟩ := (forcing_closed_truth_l Z O g pre closed (ord_env_l M A T)
    (ord_env_l E P Q) (Fin.cases vA (Fin.cases vT (fun i => i.elim0)))).mpr yes
  obtain ⟨C,S,step,ord⟩ := two_step_on_l O Z supp aW nT (g.proper p hp).1 force
  obtain ⟨X,xP⟩ := ZF.exists_cartesianProduct Z I B W
  have cV := v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim bV wV xP)
    (show M.MemberSubset C X from fun z hz => by
      obtain ⟨a,t,atp,tw,ab,_⟩ := (step.conditions z).mp hz
      exact (xP z).mpr ⟨a,ab.1,t,tw,atp⟩)
  have sV := v_relation_mem_l I rank lim cV (F:=S) (fun r hr => by
    obtain ⟨a,t,atp⟩ := step.graph r hr
    have h := (step.relation a t).mp ⟨r,atp,hr⟩
    exact ⟨a,h.1,t,h.2.1,atp⟩)
  refine ⟨C,S,cV,sV,ord,?_⟩
  intro H h
  have comp := (two_step_compose_l O Z g step ord hp vA vT h).1
  obtain ⟨f,values,mem,inj,surj⟩ := two_step_iso_l O Z g step ord vA vT
    (fun _ _ _ _ => Iff.rfl) order h hp
  exact ⟨_,comp,f,mem,inj,surj,curry_ground_l O Z g step order h comp f values inj gb j.map ck⟩

/-- A common ground forcing for a genuinely iterated extension supplies
the commuting first-stage inclusion, and the isomorphism agrees on *all*
first-stage parameters, including the newly constructed complement tree. -/
theorem steel_two_step_square
    (j : FullMap M E) {P Q : E.Domain} (order : Cond_order_d E P Q P)
    {H : E.Domain → Prop} (h : Generic_d E P Q P H)
    {C S : M.Domain} (ord : Cond_order_d M C S C) {K : M.Domain → Prop} (comp : Generic_d M C S C K)
    (iso : Miso_over_d (extension_l M Z C S C K) (extension_l E ZE P Q P H)
      (Gval_d M C S C K) (fun x => Gval_d E P Q P H (j.map x))) :
    let M₁ := extension_l M Z C S C K
    let M₂ := extension_l E ZE P Q P H
    ∃ (k : FullMap M M₁) (a : FullMap E M₁) (f : FullMap M₁ M₂) (s : FullMap E M₂),
      (∀ y, Gval_d M C S C K y (k.map y)) ∧ (∀ y, k.map y = a.map (j.map y)) ∧
      Function.Surjective f.map ∧ (∀ y, f.map (a.map y) = s.map y) ∧
      (∀ y, Gval_d E P Q P H y (s.map y)) := by
  intro M₁ M₂
  obtain ⟨f,fm,fi,fs,over⟩ := iso
  obtain ⟨iv,rt⟩ := Classical.axiomOfChoice fs
  let f₁ : FullMap M₁ M₂ := ⟨f,fi,fun x y => by
    obtain ⟨u,rfl⟩ := fs y
    exact (fm u x).symm.trans ⟨fun z => ⟨u,z,rfl⟩,fun ⟨_,z,eq⟩ => fi eq ▸ z⟩⟩
  let f₂ : FullMap M₂ M₁ := ⟨iv,fun x y eq => (rt x).symm.trans ((congrArg f eq).trans (rt y)),fun x y => by
    refine ⟨fun u => ⟨f y,?_,fi (rt (f y))⟩,?_⟩
    · simpa only [rt] using (fm y (iv x)).mp u
    · rintro ⟨v,vx,rfl⟩
      exact (fm (iv v) (iv x)).mpr (by simpa only [rt] using vx)⟩
  obtain ⟨t,ht⟩ := comp.inhabited
  obtain ⟨k,kc,kf,ki⟩ := check_map_l ord Z comp ht
  have kg y := (gval_check_map_l ord Z comp ht k kc y (k y)).mpr rfl
  obtain ⟨q,hq⟩ := h.inhabited
  obtain ⟨s,sc,sf,si⟩ := check_map_l order ZE h hq
  have sg y := (gval_check_map_l order ZE h hq s sc y (s y)).mpr rfl
  let sm : FullMap E M₂ := ⟨s,si,sf⟩
  refine ⟨⟨k,ki,kf⟩,sm.composed f₂,f₁,sm,kg,?_,fs,fun x => rt _,sg⟩
  intro y
  change k y = iv (s (j.map y))
  exact fi (((over y (k y)).mp (kg y)).unique_l order ZE h (sg (j.map y)) |>.trans (rt _).symm)

#print axioms steel_two_step_square
#print axioms steel_bounded_two_step
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
